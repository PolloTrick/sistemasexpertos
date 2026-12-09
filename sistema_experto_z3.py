"""
Práctica de Sistemas Expertos (3er Parcial) y Lógica I:
 Traductor de Lenguaje Natural, Árboles Semánticos, Encadenamiento hacia
 Adelante y hacia Atrás, Interfaz de Voz y Constantes Z3
=============================================================================
Extensiones del 3er Parcial sobre el motor del 2do Parcial:
1. Encadenamiento hacia ADELANTE (Forward Chaining):
   Deduce iterativamente todo lo concluible a partir de los hechos y muestra
   el orden exacto en que se dispara cada regla.
2. Encadenamiento hacia ATRÁS (Backward Chaining):
   A partir de una META escrita o dictada (ej. "¿voy a trabajar?"), verifica
   si se puede demostrar y muestra la cadena de reglas/submetas que la justifican.
3. Interfaz de VOZ:
   Dictado por micrófono (SpeechRecognition) y respuesta hablada (pyttsx3)
   para reglas, hechos, preguntas/metas y lectura de conclusiones.

Cómo usar en VS Code:
---------------------
- Presiona el botón '▶ Run Python File' arriba a la derecha en VS Code (o F5)
  para abrir la Interfaz Gráfica Interactiva (GUI).
- Modo consola (pruebas automáticas): python sistema_experto_z3.py --consola
- Modo interactivo por terminal:      python sistema_experto_z3.py --interactivo
"""

import array
from collections import deque
import io
import json
import math
import os
import re
import sys
import threading
import unicodedata
from contextlib import redirect_stdout
from dataclasses import dataclass, field
from datetime import datetime
from typing import Deque, Dict, List, Optional, Set, Tuple

# Importación protegida de Z3 Solver
try:
    from z3 import (  # type: ignore[import-not-found]
        Bool,
        And as Z3And,
        Or as Z3Or,
        Not as Z3Not,
        Implies as Z3Implies,
        Solver,
        sat,
        unsat,
    )
    Z3_DISPONIBLE = True
except ImportError:
    Z3_DISPONIBLE = False

# Importación protegida de librerías de Voz
try:
    import speech_recognition as sr  # type: ignore[import-not-found]
    SR_DISPONIBLE = True
except ImportError:
    sr = None
    SR_DISPONIBLE = False

try:
    import pyttsx3  # type: ignore[import-not-found]
    PYTTSX3_DISPONIBLE = True
except ImportError:
    pyttsx3 = None
    PYTTSX3_DISPONIBLE = False

try:
    import pyaudio  # type: ignore[import-not-found]
    PYAUDIO_DISPONIBLE = True
except ImportError:
    pyaudio = None
    PYAUDIO_DISPONIBLE = False

try:
    import sounddevice as sd  # type: ignore[import-not-found]
    SOUNDDEVICE_DISPONIBLE = True
except ImportError:
    sd = None
    SOUNDDEVICE_DISPONIBLE = False


MAX_MEMORIA_NODOS = 3
ARCHIVO_MEMORIA_JSON = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "memoria_ultimos_3.json"
)


# =============================================================================
# 1. REPRESENTACIÓN DE FÓRMULAS LÓGICAS (AST)
# =============================================================================

class Formula:
    """Clase base para todas las fórmulas bien formadas (FBF)."""
    def es_compuesta(self) -> bool:
        return True

    def es_literal(self) -> bool:
        return False


@dataclass(frozen=True)
class Atomo(Formula):
    letra: str
    significado: str = ""

    def es_compuesta(self) -> bool:
        return False

    def es_literal(self) -> bool:
        return True

    def __str__(self) -> str:
        return self.letra


@dataclass(frozen=True)
class Negacion(Formula):
    sub: Formula

    def es_compuesta(self) -> bool:
        return not isinstance(self.sub, Atomo)

    def es_literal(self) -> bool:
        return isinstance(self.sub, Atomo)

    def __str__(self) -> str:
        if isinstance(self.sub, (Atomo, Negacion)):
            return f"¬{self.sub}"
        return f"¬({self.sub})"


@dataclass(frozen=True)
class Conjuncion(Formula):
    izq: Formula
    der: Formula

    def _fmt(self, f: Formula) -> str:
        if isinstance(f, (Atomo, Negacion)):
            return str(f)
        return f"({f})"

    def __str__(self) -> str:
        return f"{self._fmt(self.izq)} ∧ {self._fmt(self.der)}"


@dataclass(frozen=True)
class Disyuncion(Formula):
    izq: Formula
    der: Formula

    def _fmt(self, f: Formula) -> str:
        if isinstance(f, (Atomo, Negacion)):
            return str(f)
        return f"({f})"

    def __str__(self) -> str:
        return f"{self._fmt(self.izq)} ∨ {self._fmt(self.der)}"


@dataclass(frozen=True)
class Implicacion(Formula):
    izq: Formula
    der: Formula

    def _fmt(self, f: Formula) -> str:
        if isinstance(f, (Atomo, Negacion)):
            return str(f)
        return f"({f})"

    def __str__(self) -> str:
        return f"{self._fmt(self.izq)} → {self._fmt(self.der)}"


@dataclass(frozen=True)
class Bicondicional(Formula):
    izq: Formula
    der: Formula

    def _fmt(self, f: Formula) -> str:
        if isinstance(f, (Atomo, Negacion)):
            return str(f)
        return f"({f})"

    def __str__(self) -> str:
        return f"{self._fmt(self.izq)} ↔ {self._fmt(self.der)}"


# =============================================================================
# 2. ANALIZADOR DE LENGUAJE NATURAL EN ESPAÑOL -> FÓRMULAS Y ÁTOMOS
# =============================================================================

class AnalizadorLenguajeNatural:
    """
    Traduce oraciones en español a fórmulas proposicionales bien formadas,
    identificando proposiciones simples y asignándoles letras (p, q, r...).
    """
    LETRAS_DISPONIBLES = list("pqrstuvwxyzabcdefghijklmno")

    def __init__(self):
        self.clave_a_atomo: Dict[str, Atomo] = {}
        self.letra_a_atomo: Dict[str, Atomo] = {}
        self.orden_atomos: List[Atomo] = []

    @staticmethod
    def _normalizar_clave(texto: str) -> str:
        limpio = texto.strip().lower()
        limpio = re.sub(r"^[¿¡\"'«»\s]+|[?!.\"'«»\s]+$", "", limpio)
        limpio = re.sub(r"\s+", " ", limpio)
        sin_tildes = "".join(
            c for c in unicodedata.normalize("NFD", limpio)
            if unicodedata.category(c) != "Mn"
        )
        return sin_tildes

    @staticmethod
    def _limpiar_texto_mostrar(texto: str) -> str:
        limpio = texto.strip()
        limpio = re.sub(r"^[¿¡\"'«»\s]+|[?!.\"'«»\s]+$", "", limpio)
        limpio = re.sub(r"\s+", " ", limpio)
        if limpio:
            limpio = limpio[0].lower() + limpio[1:]
        return limpio

    def obtener_o_crear_atomo(self, texto_proposicion: str) -> Atomo:
        clave = self._normalizar_clave(texto_proposicion)
        if clave in self.clave_a_atomo:
            return self.clave_a_atomo[clave]

        idx = len(self.orden_atomos)
        if idx < len(self.LETRAS_DISPONIBLES):
            letra = self.LETRAS_DISPONIBLES[idx]
        else:
            letra = f"p{idx + 1}"

        significado = self._limpiar_texto_mostrar(texto_proposicion)
        atomo = Atomo(letra=letra, significado=significado)
        self.clave_a_atomo[clave] = atomo
        self.letra_a_atomo[letra] = atomo
        self.orden_atomos.append(atomo)
        return atomo

    def buscar_atomo_existente(self, texto_proposicion: str) -> Optional[Atomo]:
        """Busca si una proposición ya existe sin crear un átomo nuevo."""
        clave = self._normalizar_clave(texto_proposicion)
        if clave in self.clave_a_atomo:
            return self.clave_a_atomo[clave]
        if clave in self.letra_a_atomo:
            return self.letra_a_atomo[clave]
        return None

    @staticmethod
    def _quitar_parentesis_externos(texto: str) -> str:
        t = texto.strip()
        while t.startswith("(") and t.endswith(")"):
            profundidad = 0
            envuelve_todo = True
            for i, ch in enumerate(t):
                if ch == "(":
                    profundidad += 1
                elif ch == ")":
                    profundidad -= 1
                    if profundidad == 0 and i < len(t) - 1:
                        envuelve_todo = False
                        break
            if envuelve_todo:
                t = t[1:-1].strip()
            else:
                break
        return t

    @staticmethod
    def _buscar_fuera_de_parentesis(texto: str, patron: str) -> Optional[re.Match]:
        for m in re.finditer(patron, texto, flags=re.IGNORECASE):
            inicio = m.start()
            prof = 0
            for ch in texto[:inicio]:
                if ch == "(":
                    prof += 1
                elif ch == ")":
                    prof = max(0, prof - 1)
            if prof == 0:
                return m
        return None

    def parsear_oracion(self, oracion: str) -> Formula:
        t = oracion.strip()
        t = re.sub(r"^[¿¡\"'«»\s]+|[?!.\"'«»\s]+$", "", t)
        t = self._quitar_parentesis_externos(t)

        # 1. Negación de frase compuesta explícita
        m_neg_comp = re.match(
            r"^(?:no\s+es\s+cierto\s+que|es\s+falso\s+que|no\s+ocurre\s+que|no\s+pasa\s+que|no\s+se\s+cumple\s+que)\s+(.+)$",
            t, flags=re.IGNORECASE
        )
        if m_neg_comp:
            return Negacion(self.parsear_oracion(m_neg_comp.group(1)))

        if re.match(r"^(?:no|¬)\s*\(.+\)$", t, flags=re.IGNORECASE):
            sub_txt = re.sub(r"^(?:no|¬)\s*", "", t, flags=re.IGNORECASE).strip()
            if self._quitar_parentesis_externos(sub_txt) != sub_txt:
                return Negacion(self.parsear_oracion(sub_txt))

        # 2. Bicondicional («si y solo si» / «si y sólo si») en nivel 0
        m_bicond = self._buscar_fuera_de_parentesis(
            t, r",?\s*\bsi\s+y\s+s[oó]lo\s+si\b\s*"
        )
        if m_bicond:
            izq = t[:m_bicond.start()].strip()
            der = t[m_bicond.end():].strip()
            return Bicondicional(self.parsear_oracion(izq), self.parsear_oracion(der))

        # 3. Condicional («si ... entonces ...» o «si ..., ...»)
        if re.match(r"^si\b", t, flags=re.IGNORECASE):
            cuerpo = re.sub(r"^si\s+", "", t, flags=re.IGNORECASE).strip()
            m_entonces = self._buscar_fuera_de_parentesis(
                cuerpo, r",?\s*\bentonces\b\s*"
            )
            if m_entonces:
                ant = cuerpo[:m_entonces.start()].strip(" ,")
                cons = cuerpo[m_entonces.end():].strip(" ,")
                return Implicacion(self.parsear_oracion(ant), self.parsear_oracion(cons))
            m_coma = self._buscar_fuera_de_parentesis(cuerpo, r",\s*")
            if m_coma:
                ant = cuerpo[:m_coma.start()].strip()
                cons = cuerpo[m_coma.end()].strip()
                return Implicacion(self.parsear_oracion(ant), self.parsear_oracion(cons))

        # Condicional sin "si" inicial pero con "entonces" o "implica que"
        m_impl = self._buscar_fuera_de_parentesis(
            t, r",?\s*\b(?:entonces|implica\s+que|por\s+lo\s+tanto)\b\s*"
        )
        if m_impl:
            ant = t[:m_impl.start()].strip(" ,")
            cons = t[m_impl.end():].strip(" ,")
            return Implicacion(self.parsear_oracion(ant), self.parsear_oracion(cons))

        # Condicional invertido: «A si B» (cuando no es «si y solo si»)
        m_si_inv = self._buscar_fuera_de_parentesis(t, r",?\s+\bsi\s+")
        if m_si_inv:
            cons = t[:m_si_inv.start()].strip(" ,")
            ant = t[m_si_inv.end():].strip(" ,")
            return Implicacion(self.parsear_oracion(ant), self.parsear_oracion(cons))

        # 4. Disyunción («o» / «o bien ... o ...») en nivel 0
        t_disy = re.sub(r"^o\s+bien\s+", "", t, flags=re.IGNORECASE).strip()
        m_disy = self._buscar_fuera_de_parentesis(
            t_disy, r",?\s+\b(?:o\s+bien|o|u)\b\s+"
        )
        if m_disy:
            izq = t_disy[:m_disy.start()].strip(" ,")
            der = t_disy[m_disy.end():].strip(" ,")
            return Disyuncion(self.parsear_oracion(izq), self.parsear_oracion(der))

        # 5. Expresión «ni A ni B» -> ¬(A ∨ B)
        m_ni = re.match(r"^ni\s+(.+?)\s+ni\s+(.+)$", t, flags=re.IGNORECASE)
        if m_ni:
            return Negacion(
                Disyuncion(
                    self.parsear_oracion(m_ni.group(1)),
                    self.parsear_oracion(m_ni.group(2))
                )
            )

        # 6. Conjunción («y» / «e» / «pero» / «además») en nivel 0
        m_conj = self._buscar_fuera_de_parentesis(
            t, r",?\s+\b(?:y|e|pero|adem[aá]s)\b\s+"
        )
        if m_conj:
            izq = t[:m_conj.start()].strip(" ,")
            der = t[m_conj.end():].strip(" ,")
            return Conjuncion(self.parsear_oracion(izq), self.parsear_oracion(der))

        # 7. Negación en proposición simple («no ...» o «¬...»)
        m_no_inicio = re.match(r"^(?:no\s+|¬\s*)(.+)$", t, flags=re.IGNORECASE)
        if m_no_inicio:
            resto = m_no_inicio.group(1).strip()
            return Negacion(self.parsear_oracion(resto))

        # Negación interna antes del verbo
        m_no_interno = re.match(r"^(.+?)\s+no\s+(.+)$", t, flags=re.IGNORECASE)
        if m_no_interno:
            frase_positiva = f"{m_no_interno.group(1).strip()} {m_no_interno.group(2).strip()}"
            return Negacion(self.obtener_o_crear_atomo(frase_positiva))

        # 8. Proposición atómica simple positiva
        return self.obtener_o_crear_atomo(t)

    def parsear_meta(self, meta_texto: str) -> Formula:
        """
        Convierte una pregunta o meta en español (ej. '¿voy a trabajar?',
        'demostrar que no llueve') en una fórmula usando los átomos existentes
        cuando coincidan, o creando uno si no aparece aún.
        """
        limpio = meta_texto.strip()
        limpio = re.sub(
            r"^(?:¿|¡|\s)*(?:se\s+puede\s+demostrar\s+(?:que\s+)?|"
            r"demostrar\s+(?:que\s+)?|probar\s+(?:que\s+)?|"
            r"es\s+cierto\s+(?:que\s+)?|ocurre\s+(?:que\s+)?|"
            r"quiero\s+saber\s+si\s+)",
            "",
            limpio,
            flags=re.IGNORECASE,
        )
        return self.parsear_oracion(limpio)


# =============================================================================
# 3. MOTOR DE ÁRBOLES SEMÁNTICOS CON MEMORIA DE LOS ÚLTIMOS 3 NODOS
# =============================================================================

@dataclass
class ItemFormula:
    """Representa una fórmula colocada en un nodo del árbol y si ya fue aplicada."""
    formula: Formula
    etiqueta: str = ""
    aplicada: bool = False

    def texto_mostrar(self) -> str:
        marca = " ✓" if self.aplicada else ""
        prefijo = f"{self.etiqueta}: " if self.etiqueta else ""
        return f"{prefijo}{self.formula}{marca}"


@dataclass
class NodoArbol:
    """
    Nodo del Árbol Semántico con memoria deslizante de sus últimos 3 nodos
    anteriores (ancestros inmediatos en la rama).
    """
    id_nodo: int = 0
    items: List[ItemFormula] = field(default_factory=list)
    hijos: List["NodoArbol"] = field(default_factory=list)
    padre: Optional["NodoArbol"] = None
    cerrada: bool = False
    motivo_cierre: str = ""
    regla_origen: str = ""
    memoria_nodos_anteriores: Deque["NodoArbol"] = field(
        default_factory=lambda: deque(maxlen=MAX_MEMORIA_NODOS)
    )

    def es_hoja(self) -> bool:
        return len(self.hijos) == 0

    def resumen_corto(self) -> str:
        formulas_str = ", ".join(str(it.formula) for it in self.items)
        return f"N{self.id_nodo}[{formulas_str}]"

    def texto_memoria_anteriores(self) -> str:
        if not self.memoria_nodos_anteriores:
            return "Sin nodos previos (Raíz)"
        return " ➔ ".join(n.resumen_corto() for n in self.memoria_nodos_anteriores)


class ConstructorArbolSemantico:
    """
    Construye el árbol semántico siguiendo las reglas de expansión α (1 rama)
    y β (2 ramas) de Lógica I, registrando en cada nodo la memoria de sus
    últimos 3 nodos anteriores.
    """

    def __init__(self, reglas: List[Tuple[str, Formula]], orden_atomos: List[Atomo]):
        self.reglas_iniciales = reglas
        self.orden_atomos = orden_atomos
        self.pasos_ejecucion: List[str] = []
        self._contador_nodos = 0
        self.ultimos_3_nodos_creados: Deque[NodoArbol] = deque(maxlen=MAX_MEMORIA_NODOS)
        self.todos_los_nodos: List[NodoArbol] = []

        self.raiz = self._crear_nodo(
            items=[ItemFormula(formula=f, etiqueta=etq) for etq, f in reglas],
            padre=None,
            regla_origen="Raíz (Base de Conocimiento)",
        )

    def _crear_nodo(
        self,
        items: List[ItemFormula],
        padre: Optional[NodoArbol],
        regla_origen: str = "",
    ) -> NodoArbol:
        self._contador_nodos += 1
        nodo = NodoArbol(
            id_nodo=self._contador_nodos,
            items=items,
            padre=padre,
            regla_origen=regla_origen,
        )
        if padre is not None:
            for anc in padre.memoria_nodos_anteriores:
                nodo.memoria_nodos_anteriores.append(anc)
            nodo.memoria_nodos_anteriores.append(padre)

        self.todos_los_nodos.append(nodo)
        self.ultimos_3_nodos_creados.append(nodo)
        return nodo

    @staticmethod
    def clasificar_formula(f: Formula) -> Tuple[str, str, List[List[Formula]]]:
        if isinstance(f, Conjuncion):
            return ("ALFA", "Conjunción (∧)", [[f.izq, f.der]])

        if isinstance(f, Disyuncion):
            return ("BETA", "Disyunción (∨)", [[f.izq], [f.der]])

        if isinstance(f, Implicacion):
            return ("BETA", "Implicación (→)", [[Negacion(f.izq)], [f.der]])

        if isinstance(f, Bicondicional):
            return ("BETA", "Bicondicional (↔)", [[f.izq, f.der], [Negacion(f.izq), Negacion(f.der)]])

        if isinstance(f, Negacion):
            sub = f.sub
            if isinstance(sub, Negacion):
                return ("ALFA", "Doble negación (¬¬)", [[sub.sub]])

            if isinstance(sub, Disyuncion):
                return ("ALFA", "Negación de disyunción (¬∨)", [[Negacion(sub.izq), Negacion(sub.der)]])

            if isinstance(sub, Implicacion):
                return ("ALFA", "Negación de implicación (¬→)", [[sub.izq, Negacion(sub.der)]])

            if isinstance(sub, Conjuncion):
                return ("BETA", "Negación de conjunción (¬∧)", [[Negacion(sub.izq)], [Negacion(sub.der)]])

            if isinstance(sub, Bicondicional):
                return (
                    "BETA",
                    "Negación de bicondicional (¬↔)",
                    [[sub.izq, Negacion(sub.der)], [Negacion(sub.izq), sub.der]]
                )

        raise ValueError(f"La fórmula '{f}' no es una fórmula compuesta expandible.")

    @staticmethod
    def obtener_literales_en_rama(hoja: NodoArbol) -> Tuple[Dict[str, bool], Optional[str]]:
        ancestros: List[NodoArbol] = []
        actual: Optional[NodoArbol] = hoja
        while actual is not None:
            ancestros.append(actual)
            actual = actual.padre
        ancestros.reverse()

        positivos = set()
        negativos = set()
        contradiccion = None

        for nodo in ancestros:
            for item in nodo.items:
                f = item.formula
                if isinstance(f, Atomo):
                    positivos.add(f.letra)
                    if f.letra in negativos and contradiccion is None:
                        contradiccion = f"{f.letra} y ¬{f.letra}"
                elif isinstance(f, Negacion) and isinstance(f.sub, Atomo):
                    letra = f.sub.letra
                    negativos.add(letra)
                    if letra in positivos and contradiccion is None:
                        contradiccion = f"{letra} y ¬{letra}"

        asignacion: Dict[str, bool] = {}
        for l in positivos:
            asignacion[l] = True
        for l in negativos:
            if l not in asignacion:
                asignacion[l] = False

        return asignacion, contradiccion

    def _actualizar_cierre(self, hoja: NodoArbol):
        _, contradiccion = self.obtener_literales_en_rama(hoja)
        if contradiccion is not None:
            hoja.cerrada = True
            hoja.motivo_cierre = contradiccion

    def _hojas_abiertas_en_subarbol(self, nodo: NodoArbol) -> List[NodoArbol]:
        if nodo.es_hoja():
            return [] if nodo.cerrada else [nodo]
        abiertas: List[NodoArbol] = []
        for h in nodo.hijos:
            abiertas.extend(self._hojas_abiertas_en_subarbol(h))
        return abiertas

    def _buscar_siguiente_formula_a_expandir(self) -> Optional[Tuple[NodoArbol, ItemFormula]]:
        candidatos_alfa: List[Tuple[int, int, NodoArbol, ItemFormula]] = []
        candidatos_beta: List[Tuple[int, int, NodoArbol, ItemFormula]] = []

        orden = 0
        cola: List[NodoArbol] = [self.raiz]
        while cola:
            nodo = cola.pop(0)
            hojas_abiertas = self._hojas_abiertas_en_subarbol(nodo)
            if not hojas_abiertas:
                continue

            for item in nodo.items:
                if item.formula.es_compuesta() and not item.aplicada:
                    tipo, _, _ = self.clasificar_formula(item.formula)
                    if tipo == "ALFA":
                        candidatos_alfa.append((len(hojas_abiertas), orden, nodo, item))
                    else:
                        candidatos_beta.append((len(hojas_abiertas), orden, nodo, item))
                    orden += 1

            for h in nodo.hijos:
                cola.append(h)

        if candidatos_alfa:
            candidatos_alfa.sort(key=lambda x: (x[0], x[1]))
            _, _, n, it = candidatos_alfa[0]
            return n, it
        if candidatos_beta:
            candidatos_beta.sort(key=lambda x: (x[0], x[1]))
            _, _, n, it = candidatos_beta[0]
            return n, it
        return None

    def construir(self):
        self._actualizar_cierre(self.raiz)
        if self.raiz.cerrada:
            self.pasos_ejecucion.append(
                f"La raíz se cierra inmediatamente por contradicción directa ({self.raiz.motivo_cierre})."
            )
            return

        num_paso = 1
        while True:
            seleccion = self._buscar_siguiente_formula_a_expandir()
            if seleccion is None:
                break

            nodo_origen, item = seleccion
            tipo, nombre_regla, ramas_generadas = self.clasificar_formula(item.formula)
            item.aplicada = True

            hojas_destino = self._hojas_abiertas_en_subarbol(nodo_origen)
            desc_ramas = " y ".join(
                "[" + ", ".join(str(x) for x in r) + "]" for r in ramas_generadas
            )
            self.pasos_ejecucion.append(
                f"Paso {num_paso}: Se aplica {nombre_regla} a '{item.formula}' ✓ "
                f"(desde N{nodo_origen.id_nodo}) en {len(hojas_destino)} rama(s) abierta(s) -> genera {desc_ramas}."
            )
            num_paso += 1

            for hoja in hojas_destino:
                if tipo == "ALFA":
                    nuevos_items = [ItemFormula(formula=f) for f in ramas_generadas[0]]
                    hijo = self._crear_nodo(
                        items=nuevos_items,
                        padre=hoja,
                        regla_origen=nombre_regla,
                    )
                    hoja.hijos = [hijo]
                    self._actualizar_cierre(hijo)
                else:
                    items_izq = [ItemFormula(formula=f) for f in ramas_generadas[0]]
                    items_der = [ItemFormula(formula=f) for f in ramas_generadas[1]]
                    hijo_izq = self._crear_nodo(
                        items=items_izq,
                        padre=hoja,
                        regla_origen=nombre_regla,
                    )
                    hijo_der = self._crear_nodo(
                        items=items_der,
                        padre=hoja,
                        regla_origen=nombre_regla,
                    )
                    hoja.hijos = [hijo_izq, hijo_der]
                    self._actualizar_cierre(hijo_izq)
                    self._actualizar_cierre(hijo_der)

    def obtener_todas_las_hojas(self) -> List[NodoArbol]:
        hojas: List[NodoArbol] = []

        def _rec(n: NodoArbol):
            if n.es_hoja():
                hojas.append(n)
            else:
                for h in n.hijos:
                    _rec(h)

        _rec(self.raiz)
        return hojas

    def renderizar_arbol_2d(self) -> str:
        def _render_nodo(nodo: NodoArbol) -> Tuple[List[str], int, int]:
            lineas_nodo = [f"[N{nodo.id_nodo}]"] + [it.texto_mostrar() for it in nodo.items]
            if nodo.es_hoja():
                if nodo.cerrada:
                    lineas_nodo.append(f"✕ ({nodo.motivo_cierre})")
                else:
                    lineas_nodo.append("◯ (Abierta)")

            ancho_propio = max((len(s) for s in lineas_nodo), default=1)
            bloque_propio = [s.center(ancho_propio) for s in lineas_nodo]
            mid_propio = ancho_propio // 2

            if nodo.es_hoja():
                return bloque_propio, ancho_propio, mid_propio

            if len(nodo.hijos) == 1:
                h_lineas, h_ancho, h_mid = _render_nodo(nodo.hijos[0])
                mid = max(mid_propio, h_mid)
                pad_arriba = mid - mid_propio
                pad_abajo = mid - h_mid
                ancho_total = max(pad_arriba + ancho_propio, pad_abajo + h_ancho)

                arriba = [(" " * pad_arriba + s).ljust(ancho_total) for s in bloque_propio]
                conector = [(" " * mid + "│").ljust(ancho_total)]
                abajo = [(" " * pad_abajo + l).ljust(ancho_total) for l in h_lineas]
                return arriba + conector + abajo, ancho_total, mid

            izq_l, izq_w, izq_mid = _render_nodo(nodo.hijos[0])
            der_l, der_w, der_mid = _render_nodo(nodo.hijos[1])

            separacion = 6
            ancho_hijos = izq_w + separacion + der_w
            pos_izq = izq_mid
            pos_der = izq_w + separacion + der_mid
            centro_rama = (pos_izq + pos_der) // 2

            mid = max(mid_propio, centro_rama)
            pad_arriba = mid - mid_propio
            offset_hijos = mid - centro_rama

            pos_izq += offset_hijos
            pos_der += offset_hijos
            centro_rama += offset_hijos

            ancho_total = max(pad_arriba + ancho_propio, offset_hijos + ancho_hijos)
            arriba = [(" " * pad_arriba + s).ljust(ancho_total) for s in bloque_propio]

            chars_rama = [" "] * ancho_total
            chars_rama[pos_izq] = "┌"
            chars_rama[pos_der] = "┐"
            for i in range(pos_izq + 1, pos_der):
                chars_rama[i] = "─"
            chars_rama[centro_rama] = "┴"
            linea_rama = "".join(chars_rama)

            altura_max = max(len(izq_l), len(der_l))
            izq_pad = izq_l + [" " * izq_w] * (altura_max - len(izq_l))
            der_pad = der_l + [" " * der_w] * (altura_max - len(der_l))

            abajo = []
            for l_i, l_d in zip(izq_pad, der_pad):
                fila = (" " * offset_hijos) + l_i + (" " * separacion) + l_d
                abajo.append(fila.ljust(ancho_total))

            return arriba + [linea_rama] + abajo, ancho_total, mid

        lineas, _, _ = _render_nodo(self.raiz)
        return "\n".join("  " + l.rstrip() for l in lineas)


# =============================================================================
# 4. MOTOR DE ENCADENAMIENTO HACIA ADELANTE Y HACIA ATRÁS (3ER PARCIAL)
# =============================================================================

@dataclass
class ResultadoAdelante:
    hechos_iniciales: Dict[str, bool]
    hechos_finales: Dict[str, bool]
    pasos_disparo: List[str]
    reglas_disparadas: List[str]
    contradiccion: Optional[str] = None
    resumen_voz: str = ""


@dataclass
class ResultadoAtras:
    meta_formula: Formula
    meta_texto: str
    demostrada: bool
    refutada: bool
    cadena_justificacion: List[str]
    resumen_voz: str = ""


class MotorEncadenamiento:
    """
    Implementa los dos motores clásicos de inferencia para Sistemas Expertos:
    1. Encadenamiento hacia ADELANTE (Forward Chaining / Guiado por datos).
    2. Encadenamiento hacia ATRÁS (Backward Chaining / Guiado por metas).
    """

    def __init__(
        self,
        reglas: List[Tuple[str, Formula]],
        letra_a_atomo: Dict[str, Atomo],
        orden_atomos: List[Atomo],
    ):
        self.reglas = reglas
        self.letra_a_atomo = letra_a_atomo
        self.orden_atomos = orden_atomos

    def _desc_atomo(self, letra: str) -> str:
        at = self.letra_a_atomo.get(letra)
        return at.significado if at else letra

    @staticmethod
    def _extraer_literales_conjunción(f: Formula) -> Optional[List[Tuple[str, bool]]]:
        """Si f es un literal o conjunción de literales, devuelve [(letra, bool), ...]."""
        if isinstance(f, Atomo):
            return [(f.letra, True)]
        if isinstance(f, Negacion) and isinstance(f.sub, Atomo):
            return [(f.sub.letra, False)]
        if isinstance(f, Conjuncion):
            izq = MotorEncadenamiento._extraer_literales_conjunción(f.izq)
            der = MotorEncadenamiento._extraer_literales_conjunción(f.der)
            if izq is not None and der is not None:
                return izq + der
        return None

    @staticmethod
    def _evaluar_formula(f: Formula, hechos: Dict[str, bool]) -> Optional[bool]:
        """
        Evalúa una fórmula bajo una memoria de trabajo parcial.
        Devuelve True, False, o None si aún faltan átomos por conocer.
        """
        if isinstance(f, Atomo):
            return hechos.get(f.letra, None)
        if isinstance(f, Negacion):
            val = MotorEncadenamiento._evaluar_formula(f.sub, hechos)
            return None if val is None else (not val)
        if isinstance(f, Conjuncion):
            v1 = MotorEncadenamiento._evaluar_formula(f.izq, hechos)
            v2 = MotorEncadenamiento._evaluar_formula(f.der, hechos)
            if v1 is False or v2 is False:
                return False
            if v1 is True and v2 is True:
                return True
            return None
        if isinstance(f, Disyuncion):
            v1 = MotorEncadenamiento._evaluar_formula(f.izq, hechos)
            v2 = MotorEncadenamiento._evaluar_formula(f.der, hechos)
            if v1 is True or v2 is True:
                return True
            if v1 is False and v2 is False:
                return False
            return None
        if isinstance(f, Implicacion):
            v1 = MotorEncadenamiento._evaluar_formula(f.izq, hechos)
            v2 = MotorEncadenamiento._evaluar_formula(f.der, hechos)
            if v1 is False or v2 is True:
                return True
            if v1 is True and v2 is False:
                return False
            return None
        if isinstance(f, Bicondicional):
            v1 = MotorEncadenamiento._evaluar_formula(f.izq, hechos)
            v2 = MotorEncadenamiento._evaluar_formula(f.der, hechos)
            if v1 is not None and v2 is not None:
                return v1 == v2
            return None
        return None

    @staticmethod
    def _explicar_condicion_cumplida(f: Formula, hechos: Dict[str, bool]) -> str:
        """Genera texto corto explicando por qué se cumplió un antecedente."""
        if isinstance(f, Atomo):
            return f"{f.letra} es V"
        if isinstance(f, Negacion) and isinstance(f.sub, Atomo):
            return f"{f.sub.letra} es F (¬{f.sub.letra})"
        if isinstance(f, Conjuncion):
            return (
                f"{MotorEncadenamiento._explicar_condicion_cumplida(f.izq, hechos)} y "
                f"{MotorEncadenamiento._explicar_condicion_cumplida(f.der, hechos)}"
            )
        if isinstance(f, Disyuncion):
            partes = []
            if MotorEncadenamiento._evaluar_formula(f.izq, hechos) is True:
                partes.append(MotorEncadenamiento._explicar_condicion_cumplida(f.izq, hechos))
            if MotorEncadenamiento._evaluar_formula(f.der, hechos) is True:
                partes.append(MotorEncadenamiento._explicar_condicion_cumplida(f.der, hechos))
            return " o ".join(partes) if partes else str(f)
        return f"{f} se cumple"

    # -------------------------------------------------------------------------
    # 1. ENCADENAMIENTO HACIA ADELANTE
    # -------------------------------------------------------------------------
    def encadenamiento_adelante(self) -> ResultadoAdelante:
        hechos: Dict[str, bool] = {}
        pasos: List[str] = []
        reglas_disparadas: List[str] = []
        contradiccion: Optional[str] = None

        # A) Cargar hechos iniciales (literales, conjunciones de literales o ¬(A ∨ B))
        reglas_produccion: List[Tuple[str, Formula, Formula]] = []
        hechos_origen: Dict[str, str] = {}

        for etq, f in self.reglas:
            lits = self._extraer_literales_conjunción(f)
            if lits is not None:
                for letra, val in lits:
                    if letra in hechos and hechos[letra] != val:
                        contradiccion = (
                            f"Contradicción directa en hechos iniciales para '{letra}' "
                            f"({self._desc_atomo(letra)})."
                        )
                    hechos[letra] = val
                    hechos_origen[letra] = etq
                resumen_lits = ", ".join(
                    f"{l} = {'V' if v else 'F'} («{self._desc_atomo(l)}»)"
                    for l, v in lits
                )
                pasos.append(f"Hecho inicial [{etq}: {f}] ➔ {resumen_lits}")
                continue

            # ¬(A ∨ B) equivale a ¬A ∧ ¬B
            if isinstance(f, Negacion) and isinstance(f.sub, Disyuncion):
                lits_neg = self._extraer_literales_conjunción(
                    Conjuncion(Negacion(f.sub.izq), Negacion(f.sub.der))
                )
                if lits_neg is not None:
                    for letra, val in lits_neg:
                        hechos[letra] = val
                        hechos_origen[letra] = etq
                    resumen_lits = ", ".join(
                        f"{l} = {'V' if v else 'F'} («{self._desc_atomo(l)}»)"
                        for l, v in lits_neg
                    )
                    pasos.append(f"Hecho inicial [{etq}: {f}] ➔ {resumen_lits}")
                    continue

            if isinstance(f, Implicacion):
                reglas_produccion.append((etq, f.izq, f.der))
            elif isinstance(f, Bicondicional):
                reglas_produccion.append((f"{etq} (→)", f.izq, f.der))
                reglas_produccion.append((f"{etq} (←)", f.der, f.izq))

        hechos_iniciales = dict(hechos)

        # B) Ciclo de disparo de reglas hacia adelante hasta alcanzar punto fijo
        reglas_usadas: Set[str] = set()
        cambio = True
        while cambio and contradiccion is None:
            cambio = False
            for etq_regla, ant, cons in reglas_produccion:
                if etq_regla in reglas_usadas:
                    continue

                if self._evaluar_formula(ant, hechos) is True:
                    conclusiones = self._extraer_literales_conjunción(cons)
                    if conclusiones is None:
                        continue

                    razon = self._explicar_condicion_cumplida(ant, hechos)
                    nuevas_deducciones = []
                    for letra_c, val_c in conclusiones:
                        if letra_c in hechos:
                            if hechos[letra_c] != val_c:
                                contradiccion = (
                                    f"Contradicción al disparar {etq_regla}: "
                                    f"se intenta deducir {letra_c} = {'V' if val_c else 'F'} "
                                    f"pero ya se sabía {letra_c} = {'V' if hechos[letra_c] else 'F'}."
                                )
                                pasos.append(
                                    f"✕ {etq_regla} ({ant} → {cons}) se dispara porque {razon} "
                                    f"➔ ¡CONTRADICCIÓN en {letra_c}!"
                                )
                                break
                        else:
                            hechos[letra_c] = val_c
                            hechos_origen[letra_c] = etq_regla
                            nuevas_deducciones.append(
                                f"{letra_c} = {'V' if val_c else 'F'} («{self._desc_atomo(letra_c)}»)"
                            )
                            cambio = True

                    if contradiccion is not None:
                        break

                    reglas_usadas.add(etq_regla)
                    reglas_disparadas.append(etq_regla)
                    if nuevas_deducciones:
                        ded_txt = ", ".join(nuevas_deducciones)
                        pasos.append(
                            f"{etq_regla} se dispara porque {razon} → {ded_txt}"
                        )
                    else:
                        pasos.append(
                            f"{etq_regla} se confirma porque {razon} (conclusión ya conocida)"
                        )

        # C) Construir resumen hablado amigable
        nuevos = [
            f"{'sí' if hechos[a.letra] else 'no'} {a.significado}"
            for a in self.orden_atomos
            if a.letra in hechos and a.letra not in hechos_iniciales
        ]
        if contradiccion:
            resumen_voz = f"Se detectó una contradicción en las reglas. {contradiccion}"
        elif nuevos:
            resumen_voz = (
                "Con el encadenamiento hacia adelante se concluye que: "
                + ", ".join(nuevos)
                + "."
            )
        else:
            resumen_voz = (
                "No se pudieron deducir nuevos hechos adicionales a partir de los datos iniciales."
            )

        return ResultadoAdelante(
            hechos_iniciales=hechos_iniciales,
            hechos_finales=hechos,
            pasos_disparo=pasos,
            reglas_disparadas=reglas_disparadas,
            contradiccion=contradiccion,
            resumen_voz=resumen_voz,
        )

    # -------------------------------------------------------------------------
    # 2. ENCADENAMIENTO HACIA ATRÁS
    # -------------------------------------------------------------------------
    def encadenamiento_atras(self, meta_formula: Formula, meta_texto: str) -> ResultadoAtras:
        # Recolectar hechos iniciales conocidos y reglas de producción
        hechos_base: Dict[str, Tuple[bool, str]] = {}
        reglas_prod: List[Tuple[str, Formula, Formula]] = []

        for etq, f in self.reglas:
            lits = self._extraer_literales_conjunción(f)
            if lits is not None:
                for letra, val in lits:
                    hechos_base[letra] = (val, etq)
                continue
            if isinstance(f, Negacion) and isinstance(f.sub, Disyuncion):
                lits_neg = self._extraer_literales_conjunción(
                    Conjuncion(Negacion(f.sub.izq), Negacion(f.sub.der))
                )
                if lits_neg is not None:
                    for letra, val in lits_neg:
                        hechos_base[letra] = (val, etq)
                    continue
            if isinstance(f, Implicacion):
                reglas_prod.append((etq, f.izq, f.der))
            elif isinstance(f, Bicondicional):
                reglas_prod.append((f"{etq} (→)", f.izq, f.der))
                reglas_prod.append((f"{etq} (←)", f.der, f.izq))

        def _probar_objetivo(
            objetivo: Formula, visitados: Set[str], nivel: int
        ) -> Tuple[bool, List[str]]:
            sangria = "   " * nivel

            # Caso 1: Objetivo es un literal (p o ¬p)
            if isinstance(objetivo, Atomo) or (
                isinstance(objetivo, Negacion) and isinstance(objetivo.sub, Atomo)
            ):
                if isinstance(objetivo, Atomo):
                    letra_obj, val_obj = objetivo.letra, True
                else:
                    assert isinstance(objetivo.sub, Atomo)
                    letra_obj, val_obj = objetivo.sub.letra, False

                desc_obj = self._desc_atomo(letra_obj)
                clave_vis = f"{letra_obj}={val_obj}"

                # 1a. ¿Está en los hechos iniciales?
                if letra_obj in hechos_base:
                    val_conocido, etq_h = hechos_base[letra_obj]
                    if val_conocido == val_obj:
                        return True, [
                            f"{sangria}✓ Meta '{objetivo}' («{desc_obj}» = {'V' if val_obj else 'F'}) "
                            f"es un HECHO conocido en {etq_h}."
                        ]
                    return False, [
                        f"{sangria}✕ Meta '{objetivo}' contradice al hecho conocido en {etq_h} "
                        f"({letra_obj} = {'V' if val_conocido else 'F'})."
                    ]

                if clave_vis in visitados:
                    return False, [f"{sangria}↺ Ciclo detectado intentando probar '{objetivo}'."]

                nuevos_vis = set(visitados)
                nuevos_vis.add(clave_vis)

                # 1b. Buscar reglas cuyo consecuente contenga el literal objetivo
                candidatas = []
                for etq_r, ant_r, cons_r in reglas_prod:
                    lits_cons = self._extraer_literales_conjunción(cons_r)
                    if lits_cons is not None and (letra_obj, val_obj) in lits_cons:
                        candidatas.append((etq_r, ant_r, cons_r))

                if not candidatas:
                    return False, [
                        f"{sangria}✕ No hay hechos ni reglas que permitan deducir '{objetivo}' («{desc_obj}»)."
                    ]

                trazas_fallidas = []
                for etq_r, ant_r, cons_r in candidatas:
                    ok_ant, traza_ant = _probar_objetivo(ant_r, nuevos_vis, nivel + 1)
                    if ok_ant:
                        linea_meta = (
                            f"{sangria}✓ Meta '{objetivo}' («{desc_obj}» = {'V' if val_obj else 'F'}) "
                            f"demostrada por {etq_r} ({ant_r} → {cons_r}):"
                        )
                        return True, [linea_meta] + traza_ant
                    else:
                        trazas_fallidas.extend(
                            [f"{sangria}• Intento fallido con {etq_r} ({ant_r} → {cons_r}):"]
                            + traza_ant
                        )
                return False, trazas_fallidas

            # Caso 2: Objetivo es una Conjunción (A ∧ B) -> demostrar ambas submetas
            if isinstance(objetivo, Conjuncion):
                ok1, tr1 = _probar_objetivo(objetivo.izq, visitados, nivel + 1)
                if not ok1:
                    return False, [f"{sangria}✕ No se cumplió la submeta '{objetivo.izq}':"] + tr1
                ok2, tr2 = _probar_objetivo(objetivo.der, visitados, nivel + 1)
                if not ok2:
                    return False, [f"{sangria}✕ No se cumplió la submeta '{objetivo.der}':"] + tr2
                return True, (
                    [f"{sangria}✓ Conjunción '{objetivo}' demostrada (ambas submetas válidas):"]
                    + tr1
                    + tr2
                )

            # Caso 3: Objetivo es una Disyunción (A ∨ B) -> basta demostrar una
            if isinstance(objetivo, Disyuncion):
                ok1, tr1 = _probar_objetivo(objetivo.izq, visitados, nivel + 1)
                if ok1:
                    return True, [f"{sangria}✓ Disyunción '{objetivo}' demostrada por '{objetivo.izq}':"] + tr1
                ok2, tr2 = _probar_objetivo(objetivo.der, visitados, nivel + 1)
                if ok2:
                    return True, [f"{sangria}✓ Disyunción '{objetivo}' demostrada por '{objetivo.der}':"] + tr2
                return False, [f"{sangria}✕ Ninguna rama de '{objetivo}' pudo demostrarse:"] + tr1 + tr2

            # Caso 4: Doble negación ¬¬A
            if isinstance(objetivo, Negacion) and isinstance(objetivo.sub, Negacion):
                return _probar_objetivo(objetivo.sub.sub, visitados, nivel)

            return False, [f"{sangria}✕ Meta '{objetivo}' no es reducible a literales/conectivos básicos."]

        demostrada, cadena = _probar_objetivo(meta_formula, set(), 0)

        # Verificar también si la negación de la meta está demostrada (refutación)
        refutada = False
        if not demostrada:
            meta_contraria = (
                meta_formula.sub
                if isinstance(meta_formula, Negacion)
                else Negacion(meta_formula)
            )
            ok_contraria, traza_contraria = _probar_objetivo(meta_contraria, set(), 0)
            if ok_contraria:
                refutada = True
                cadena.append("")
                cadena.append(
                    f"ℹ Sin embargo, sí se demostró lo contrario ('{meta_contraria}'):"
                )
                cadena.extend(traza_contraria)

        # Resumen para lectura por voz
        if demostrada:
            resumen_voz = f"Sí, se demuestra que {meta_texto}."
        elif refutada:
            resumen_voz = (
                f"No se cumple que {meta_texto}; de hecho, las reglas demuestran lo contrario."
            )
        else:
            resumen_voz = (
                f"No se pudo demostrar que {meta_texto} con los hechos y reglas actuales."
            )

        return ResultadoAtras(
            meta_formula=meta_formula,
            meta_texto=meta_texto,
            demostrada=demostrada,
            refutada=refutada,
            cadena_justificacion=cadena,
            resumen_voz=resumen_voz,
        )


# =============================================================================
# 5. INTERFAZ DE VOZ (MICRÓFONO + SÍNTESIS DE VOZ EN ESPAÑOL)
# =============================================================================

class InterfazVoz:
    """
    Gestiona el reconocimiento de voz (SpeechRecognition) y la síntesis de voz
    (pyttsx3) en español, funcionando de forma segura incluso si faltan librerías.
    """

    def __init__(self):
        self.disponible_stt = SR_DISPONIBLE
        self.disponible_tts = PYTTSX3_DISPONIBLE
        self._lock_tts = threading.Lock()
        self._grabando_manual = False
        self._stop_event = threading.Event()
        self._chunks_manual: List[Tuple[bytes, float]] = []
        self._sample_rate_manual = 16000
        self._hilo_manual: Optional[threading.Thread] = None
        self._error_manual: Optional[str] = None

    def puede_grabar_manual(self) -> bool:
        return bool(self.disponible_stt and sr is not None and SOUNDDEVICE_DISPONIBLE and sd is not None)

    def iniciar_grabacion_manual(self) -> Tuple[bool, str]:
        """Inicia grabación continua con sounddevice hasta llamar a detener_grabacion_y_transcribir()."""
        if not self.disponible_stt or sr is None:
            return (
                False,
                "La librería 'SpeechRecognition' no está instalada.\n"
                "Ejecuta: python -m pip install SpeechRecognition pyttsx3 sounddevice",
            )
        if not SOUNDDEVICE_DISPONIBLE or sd is None:
            return (
                False,
                "Falta 'sounddevice' para el pulsador de grabación.\n"
                "Ejecuta: python -m pip install sounddevice",
            )
        if self._grabando_manual:
            return False, "Ya hay una grabación en curso."

        try:
            info_mic = sd.query_devices(kind="input")
            self._sample_rate_manual = int(info_mic.get("default_samplerate", 16000))
        except Exception:
            self._sample_rate_manual = 16000

        self._chunks_manual = []
        self._error_manual = None
        self._stop_event.clear()
        self._grabando_manual = True

        def _grabar():
            chunk_frames = max(256, int(self._sample_rate_manual * 0.1))
            max_chunks = 900  # límite de seguridad: 90 segundos
            try:
                with sd.RawInputStream(
                    samplerate=self._sample_rate_manual,
                    channels=1,
                    dtype="int16",
                    blocksize=chunk_frames,
                ) as stream:
                    while not self._stop_event.is_set() and len(self._chunks_manual) < max_chunks:
                        data, _ = stream.read(chunk_frames)
                        raw = bytes(data)
                        self._chunks_manual.append((raw, self._rms_int16(raw)))
            except Exception as exc:
                self._error_manual = f"Error al grabar audio: {exc}"
            finally:
                self._grabando_manual = False

        self._hilo_manual = threading.Thread(target=_grabar, daemon=True)
        self._hilo_manual.start()
        return True, "Grabando..."

    @staticmethod
    def _segmentar_por_pausas(
        chunks_rms: List[Tuple[bytes, float]], pausa_chunks: int = 7, pad_chunks: int = 2
    ) -> List[bytes]:
        """Divide una grabación en segmentos cuando detecta pausas de >= 0.7 s."""
        if not chunks_rms:
            return []
        rms_vals = sorted(r for _, r in chunks_rms)
        p20 = rms_vals[max(0, int(len(rms_vals) * 0.20))]
        umbral = max(p20 * 2.2, 200.0)

        es_voz = [r >= umbral for _, r in chunks_rms]
        i = 0
        n = len(es_voz)
        while i < n:
            if not es_voz[i]:
                j = i
                while j < n and not es_voz[j]:
                    j += 1
                if i > 0 and j < n and (j - i) < pausa_chunks:
                    for k in range(i, j):
                        es_voz[k] = True
                i = j
            else:
                i += 1

        segmentos: List[bytes] = []
        i = 0
        while i < n:
            if es_voz[i]:
                j = i
                while j < n and es_voz[j]:
                    j += 1
                if (j - i) >= 3:
                    ini = max(0, i - pad_chunks)
                    fin = min(n, j + pad_chunks)
                    segmentos.append(b"".join(chunks_rms[k][0] for k in range(ini, fin)))
                i = j
            else:
                i += 1

        if not segmentos:
            segmentos.append(b"".join(raw for raw, _ in chunks_rms))
        return segmentos

    def detener_grabacion_y_transcribir(
        self, separar_por_pausas: bool = False
    ) -> Tuple[bool, str]:
        """Detiene la grabación manual y transcribe todo el audio (separando por pausas si aplica)."""
        self._stop_event.set()
        if self._hilo_manual is not None:
            self._hilo_manual.join(timeout=3.0)
            self._hilo_manual = None
        self._grabando_manual = False

        if self._error_manual:
            return False, self._error_manual
        if not self._chunks_manual or sr is None:
            return False, "No se capturó audio. Intenta hablar más cerca del micrófono."

        chunks_copia = list(self._chunks_manual)
        self._chunks_manual = []
        recognizer = sr.Recognizer()

        if separar_por_pausas:
            segmentos = self._segmentar_por_pausas(chunks_copia, pausa_chunks=7, pad_chunks=2)
            textos: List[str] = []
            for raw_seg in segmentos:
                audio_seg = sr.AudioData(raw_seg, self._sample_rate_manual, 2)
                try:
                    t_seg = recognizer.recognize_google(audio_seg, language="es-MX").strip()
                    if t_seg:
                        textos.append(self.formatear_dictado_voz(t_seg))
                except sr.UnknownValueError:
                    continue
                except sr.RequestError as exc:
                    return False, f"No se pudo conectar al servicio de reconocimiento de voz: {exc}"
            if not textos:
                return False, "No se entendió lo que dijiste. Intenta hablar un poco más claro."
            return True, "\n".join(textos)

        raw_audio = b"".join(raw for raw, _ in chunks_copia)
        audio = sr.AudioData(raw_audio, self._sample_rate_manual, 2)
        try:
            texto = recognizer.recognize_google(audio, language="es-MX")
            return True, texto.strip()
        except sr.UnknownValueError:
            return False, "No se entendió lo que dijiste. Intenta hablar un poco más claro."
        except sr.RequestError as exc:
            return False, f"No se pudo conectar al servicio de reconocimiento de voz: {exc}"

    def estado_texto(self) -> str:
        if not self.disponible_stt:
            stt_s = "Falta SpeechRecognition"
        elif PYAUDIO_DISPONIBLE or SOUNDDEVICE_DISPONIBLE:
            stt_s = "Micrófono OK"
        else:
            stt_s = "Falta sounddevice"
        tts_s = "Voz OK" if self.disponible_tts else "Falta pyttsx3"
        return f"Voz ({stt_s} | {tts_s})"

    def hablar(self, texto: str, asincrono: bool = True) -> Tuple[bool, str]:
        """Lee en voz alta el texto usando pyttsx3."""
        if not self.disponible_tts or pyttsx3 is None:
            return False, "pyttsx3 no está instalado (pip install pyttsx3)."

        def _run():
            with self._lock_tts:
                try:
                    engine = pyttsx3.init()
                    engine.setProperty("rate", 165)
                    # Intentar seleccionar una voz en español si existe
                    for v in engine.getProperty("voices") or []:
                        nombre_v = f"{getattr(v, 'name', '')} {getattr(v, 'id', '')}".lower()
                        if "spanish" in nombre_v or "español" in nombre_v or "es-" in nombre_v or "es_" in nombre_v:
                            engine.setProperty("voice", v.id)
                            break
                    engine.say(texto)
                    engine.runAndWait()
                    engine.stop()
                except Exception:
                    pass

        if asincrono:
            threading.Thread(target=_run, daemon=True).start()
        else:
            _run()
        return True, "OK"

    @staticmethod
    def formatear_dictado_voz(texto: str) -> str:
        """
        Formatea el texto dictado por micrófono:
        - Convierte palabras de puntuación ('punto', 'coma', 'nueva línea', 'siguiente regla')
        - Separa automáticamente múltiples reglas 'Si ... entonces ...' en líneas distintas
        - Agrega coma antes de 'entonces' y mayúscula inicial en cada línea
        """
        t = " ".join(texto.strip().split())
        if not t:
            return ""

        t = re.sub(
            r"\b(nueva línea|salto de línea|siguiente línea|siguiente regla|punto y aparte|punto)\b",
            "\n",
            t,
            flags=re.IGNORECASE,
        )
        t = re.sub(r"\s*,\s*|\s+\bcoma\b\s+", ", ", t, flags=re.IGNORECASE)
        t = re.sub(r"[.;]+\s*", "\n", t)

        lineas_raw = [l.strip() for l in t.splitlines() if l.strip()]
        lineas_finales: List[str] = []
        for linea in lineas_raw:
            partes = re.split(
                r"(?i)(?<!y solo )(?<!solo )\s+(?=si\s+(?!y\s+solo\s+si\b))",
                linea,
            )
            acum: List[str] = []
            for p in partes:
                p = p.strip()
                if not p:
                    continue
                if acum and re.search(r"\bentonces\b", acum[-1], re.IGNORECASE):
                    acum.append(p)
                elif acum:
                    acum[-1] = f"{acum[-1]} {p}"
                else:
                    acum.append(p)

            for item in acum:
                item = re.sub(r"(?i)(?<!,)\s+\bentonces\b", ", entonces", item)
                item = item.strip(" ,")
                if item:
                    item = item[0].upper() + item[1:]
                    lineas_finales.append(item)

        return "\n".join(lineas_finales)

    @staticmethod
    def _rms_int16(raw_bytes: bytes) -> float:
        """Calcula el nivel RMS de audio PCM 16-bit sin depender de audioop/numpy."""
        muestras = array.array("h")
        muestras.frombytes(raw_bytes)
        if not muestras:
            return 0.0
        suma_cuadrados = sum(m * m for m in muestras)
        return math.sqrt(suma_cuadrados / len(muestras))

    def _grabar_con_sounddevice(
        self, timeout: int = 6, phrase_time_limit: int = 12
    ):
        """Graba audio del micrófono usando sounddevice (compatible con Python 3.12-3.14)."""
        try:
            info_mic = sd.query_devices(kind="input")
            sample_rate = int(info_mic.get("default_samplerate", 16000))
        except Exception:
            sample_rate = 16000
        chunk_frames = int(sample_rate * 0.1)  # 100 ms por bloque
        calibracion_chunks = 5                 # 0.5 s de ruido ambiente
        silencio_max_chunks = 12               # 1.2 s de silencio para cortar
        max_espera_chunks = max(1, int(timeout / 0.1))
        max_frase_chunks = max(1, int(phrase_time_limit / 0.1))

        energias_ruido: List[float] = []
        grabando = False
        silencio_consecutivo = 0
        chunks_grabados: List[bytes] = []

        with sd.RawInputStream(
            samplerate=sample_rate, channels=1, dtype="int16", blocksize=chunk_frames
        ) as stream:
            for _ in range(calibracion_chunks):
                data, _ = stream.read(chunk_frames)
                energias_ruido.append(self._rms_int16(bytes(data)))

            ruido_base = (
                sum(energias_ruido) / len(energias_ruido) if energias_ruido else 150.0
            )
            umbral = max(ruido_base * 1.8, 220.0)

            espera_actual = 0
            while True:
                data, _ = stream.read(chunk_frames)
                raw = bytes(data)
                rms = self._rms_int16(raw)

                if not grabando:
                    if rms >= umbral:
                        grabando = True
                        chunks_grabados.append(raw)
                        silencio_consecutivo = 0
                    else:
                        espera_actual += 1
                        if espera_actual >= max_espera_chunks:
                            raise sr.WaitTimeoutError(
                                "No se detectó voz dentro del tiempo límite."
                            )
                else:
                    chunks_grabados.append(raw)
                    if rms < umbral * 0.85:
                        silencio_consecutivo += 1
                    else:
                        silencio_consecutivo = 0

                    if (
                        silencio_consecutivo >= silencio_max_chunks
                        or len(chunks_grabados) >= max_frase_chunks
                    ):
                        break

        return sr.AudioData(b"".join(chunks_grabados), sample_rate, 2)

    def escuchar_espanol(self, timeout: int = 6, phrase_time_limit: int = 12) -> Tuple[bool, str]:
        """Escucha por el micrófono y devuelve (exito, texto_transcrito_o_error)."""
        if not self.disponible_stt or sr is None:
            return (
                False,
                "La librería 'SpeechRecognition' no está instalada.\n"
                "Instala en tu terminal de VS Code:\n"
                "python -m pip install SpeechRecognition pyttsx3 sounddevice",
            )

        recognizer = sr.Recognizer()
        audio = None

        if PYAUDIO_DISPONIBLE:
            try:
                with sr.Microphone() as source:
                    recognizer.adjust_for_ambient_noise(source, duration=0.6)
                    audio = recognizer.listen(
                        source, timeout=timeout, phrase_time_limit=phrase_time_limit
                    )
            except sr.WaitTimeoutError:
                return False, "No se detectó voz a tiempo. Intenta hablar más cerca del micrófono."
            except (OSError, AttributeError):
                audio = None
            except Exception as exc:
                return False, f"Error al acceder al micrófono: {exc}"

        if audio is None:
            if not SOUNDDEVICE_DISPONIBLE or sd is None:
                return (
                    False,
                    "Falta un controlador de micrófono (sounddevice o PyAudio).\n"
                    "En tu terminal de VS Code ejecuta:\n"
                    "python -m pip install sounddevice",
                )
            try:
                audio = self._grabar_con_sounddevice(
                    timeout=timeout, phrase_time_limit=phrase_time_limit
                )
            except sr.WaitTimeoutError:
                return False, "No se detectó voz a tiempo. Intenta hablar más cerca del micrófono."
            except Exception as exc:
                return False, f"Error al grabar con sounddevice: {exc}"

        try:
            texto = recognizer.recognize_google(audio, language="es-MX")
            return True, texto.strip()
        except sr.UnknownValueError:
            return False, "No se entendió lo que dijiste. Intenta hablar un poco más claro."
        except sr.RequestError as exc:
            return False, f"No se pudo conectar al servicio de reconocimiento de voz: {exc}"


# =============================================================================
# 6. GESTOR DE MEMORIA PERSISTENTE (ÚLTIMOS 3 ÁRBOLES / CONSULTAS)
# =============================================================================

class GestorMemoriaReciente:
    """
    Guarda en memoria (y en un archivo JSON local) los últimos 3 árboles /
    consultas evaluadas junto con sus nodos y modelos resultantes.
    """

    def __init__(self, max_items: int = MAX_MEMORIA_NODOS):
        self.max_items = max_items
        self.historial: Deque[Dict] = deque(maxlen=max_items)
        self._cargar_desde_disco()

    def _cargar_desde_disco(self):
        if os.path.exists(ARCHIVO_MEMORIA_JSON):
            try:
                with open(ARCHIVO_MEMORIA_JSON, "r", encoding="utf-8") as f:
                    datos = json.load(f)
                if isinstance(datos, list):
                    for item in datos[-self.max_items:]:
                        self.historial.append(item)
            except Exception:
                pass

    def _guardar_en_disco(self):
        try:
            with open(ARCHIVO_MEMORIA_JSON, "w", encoding="utf-8") as f:
                json.dump(list(self.historial), f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def registrar_ejecucion(
        self,
        oraciones: List[str],
        formulas: List[str],
        ultimos_3_nodos: List[str],
        resumen_resultado: str,
    ):
        norm_actual = [o.strip().lower() for o in oraciones]
        existentes = [
            item for item in self.historial
            if [x.strip().lower() for x in item.get("oraciones", [])] != norm_actual
        ]
        self.historial.clear()
        for item in existentes:
            self.historial.append(item)

        nuevo_registro = {
            "hora": datetime.now().strftime("%H:%M:%S"),
            "oraciones": oraciones,
            "formulas": formulas,
            "ultimos_3_nodos": ultimos_3_nodos,
            "resumen_resultado": resumen_resultado,
        }
        self.historial.append(nuevo_registro)
        self._guardar_en_disco()

    def obtener_ultimos_3(self) -> List[Dict]:
        return list(reversed(self.historial))


# =============================================================================
# 7. INTEGRACIÓN Y REPORTE COMPLETO DEL SISTEMA DE REGLAS
# =============================================================================

class SistemaReglasSemantico:
    """
    Integra el analizador en español, la tabla de átomos, el árbol semántico
    con memoria de los últimos 3 nodos, el motor de encadenamiento hacia adelante
    y atrás, y la conversión a constantes Z3.
    """

    def __init__(self, titulo: str = "Evaluación de Base de Conocimiento"):
        self.titulo = titulo
        self.analizador = AnalizadorLenguajeNatural()
        self.oraciones_originales: List[str] = []
        self.reglas: List[Tuple[str, Formula]] = []
        self.constructor: Optional[ConstructorArbolSemantico] = None

    def cargar_reglas(self, oraciones: List[str]):
        for idx, texto in enumerate(oraciones, start=1):
            if not texto.strip():
                continue
            self.oraciones_originales.append(texto.strip())
            formula = self.analizador.parsear_oracion(texto)
            etiqueta = f"R{idx}"
            self.reglas.append((etiqueta, formula))

    def construir_arbol(self) -> ConstructorArbolSemantico:
        self.constructor = ConstructorArbolSemantico(
            self.reglas, self.analizador.orden_atomos
        )
        self.constructor.construir()
        return self.constructor

    def crear_motor_encadenamiento(self) -> MotorEncadenamiento:
        return MotorEncadenamiento(
            self.reglas,
            self.analizador.letra_a_atomo,
            self.analizador.orden_atomos,
        )

    def ejecutar_encadenamiento_adelante(self) -> ResultadoAdelante:
        motor = self.crear_motor_encadenamiento()
        return motor.encadenamiento_adelante()

    def ejecutar_encadenamiento_atras(self, meta_texto: str) -> ResultadoAtras:
        meta_formula = self.analizador.parsear_meta(meta_texto)
        meta_limpia = self.analizador._limpiar_texto_mostrar(
            re.sub(
                r"^(?:¿|¡|\s)*(?:se\s+puede\s+demostrar\s+(?:que\s+)?|"
                r"demostrar\s+(?:que\s+)?|probar\s+(?:que\s+)?|"
                r"es\s+cierto\s+(?:que\s+)?|ocurre\s+(?:que\s+)?)",
                "",
                meta_texto.strip(),
                flags=re.IGNORECASE,
            )
        )
        motor = self.crear_motor_encadenamiento()
        return motor.encadenamiento_atras(meta_formula, meta_limpia)

    def obtener_resumen_modelos(self) -> Tuple[bool, int, int, List[Tuple[str, str]]]:
        if self.constructor is None:
            self.construir_arbol()
        assert self.constructor is not None

        hojas = self.constructor.obtener_todas_las_hojas()
        cerradas = [h for h in hojas if h.cerrada]
        abiertas = [h for h in hojas if not h.cerrada]

        modelos: List[Tuple[str, str]] = []
        for hoja in abiertas:
            asignacion, _ = self.constructor.obtener_literales_en_rama(hoja)
            partes_modelo = []
            detalles_significado = []
            for atomo in self.analizador.orden_atomos:
                if atomo.letra in asignacion:
                    val_str = "V" if asignacion[atomo.letra] else "F"
                    partes_modelo.append(f"{atomo.letra} = {val_str}")
                    estado_nl = (
                        f"sí «{atomo.significado}»"
                        if asignacion[atomo.letra]
                        else f"no «{atomo.significado}»"
                    )
                    detalles_significado.append(estado_nl)
                else:
                    partes_modelo.append(f"{atomo.letra} = V/F (libre)")
            modelos.append((", ".join(partes_modelo), ", ".join(detalles_significado)))

        return (len(abiertas) > 0, len(cerradas), len(abiertas), modelos)

    def ejecutar_y_mostrar(self, meta_prueba: Optional[str] = None):
        print("\n" + "═" * 74)
        print(f" {self.titulo.upper()}")
        print("═" * 74)

        print("\n1. REGLAS Y HECHOS EN LENGUAJE NATURAL (ENTRADA):")
        for idx, oracion in enumerate(self.oraciones_originales, start=1):
            print(f"   • Regla {idx}: «{oracion}»")

        print("\n2. TABLA DE ÁTOMOS (PROPOSICIONES SIMPLES):")
        print(f"   ┌─────────┬────────────────────────────────────────────────────────┐")
        print(f"   │ Símbolo │ Significado (Proposición Simple)                       │")
        print(f"   ├─────────┼────────────────────────────────────────────────────────┤")
        for atomo in self.analizador.orden_atomos:
            print(f"   │    {atomo.letra:<4} │ {atomo.significado:<54} │")
        print(f"   └─────────┴────────────────────────────────────────────────────────┘")

        print("\n3. TRADUCCIÓN A FÓRMULAS LÓGICAS BIEN FORMADAS:")
        for etiqueta, formula in self.reglas:
            print(f"   • {etiqueta}: {formula}")

        constructor = self.construir_arbol()

        print("\n4. APLICACIÓN DE REGLAS DE EXPANSIÓN (ÁRBOL SEMÁNTICO):")
        if constructor.pasos_ejecucion:
            for paso in constructor.pasos_ejecucion:
                print(f"   - {paso}")
        else:
            print("   - Todas las fórmulas iniciales ya son literales simples.")

        print("\n5. VISUALIZACIÓN DEL ÁRBOL SEMÁNTICO:")
        print("   (Leyenda: ✓ = fórmula aplicada | ✕ = rama cerrada | ◯ = rama abierta)\n")
        print(constructor.renderizar_arbol_2d())

        print("\n6. ENCADENAMIENTO HACIA ADELANTE (FORWARD CHAINING):")
        res_adelante = self.ejecutar_encadenamiento_adelante()
        for paso_ad in res_adelante.pasos_disparo:
            print(f"   • {paso_ad}")
        if res_adelante.contradiccion:
            print(f"   ✕ {res_adelante.contradiccion}")
        else:
            concl_str = ", ".join(
                f"{a.letra} = {'V' if res_adelante.hechos_finales[a.letra] else 'F'} («{a.significado}»)"
                for a in self.analizador.orden_atomos
                if a.letra in res_adelante.hechos_finales
            )
            print(f"   ➔ Estado deducido: {concl_str or '(sin hechos deducidos)'}")

        if meta_prueba:
            print(f"\n7. ENCADENAMIENTO HACIA ATRÁS (META: «{meta_prueba}»):")
            res_atras = self.ejecutar_encadenamiento_atras(meta_prueba)
            estado_m = (
                "✓ DEMOSTRADA"
                if res_atras.demostrada
                else ("✕ REFUTADA (lo contrario es verdadero)" if res_atras.refutada else "✕ NO DEMOSTRABLE")
            )
            print(f"   Meta simbólica: {res_atras.meta_formula}  |  Resultado: {estado_m}")
            for lin in res_atras.cadena_justificacion:
                print(f"   {lin}")

        print("\n8. MEMORIA DE NODOS (ÚLTIMOS 3 NODOS ANTERIORES POR NODO):")
        for n in constructor.todos_los_nodos:
            estado_n = (
                f" [✕ Cerrada: {n.motivo_cierre}]"
                if n.cerrada
                else (" [◯ Rama Abierta]" if n.es_hoja() else "")
            )
            print(
                f"   • {n.resumen_corto()}{estado_n}\n"
                f"     └─ Memoria (últimos 3 nodos anteriores): {n.texto_memoria_anteriores()}"
            )

        satisfacible, n_cerradas, n_abiertas, modelos = self.obtener_resumen_modelos()
        print("\n9. RESULTADO Y CONDICIONES DE CUMPLIMIENTO (MODELOS):")
        print(
            f"   • Resumen de ramas: {n_cerradas} cerrada(s) (✕) y "
            f"{n_abiertas} abierta(s) (◯)."
        )

        if not satisfacible:
            print("   • CONCLUSIÓN: La base de conocimiento es INSATISFACIBLE (inconsistente).")
        else:
            print("   • CONCLUSIÓN: La base de conocimiento es SATISFACIBLE (consistente):")
            for idx, (mod_txt, interp_txt) in enumerate(modelos, start=1):
                print(f"     - Rama abierta {idx}: {mod_txt}")
                print(f"       Interpretación: {interp_txt}.")

        self._mostrar_equivalencia_z3()
        print("═" * 74 + "\n")

    def obtener_reporte_texto(self, meta_prueba: Optional[str] = None) -> str:
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.ejecutar_y_mostrar(meta_prueba=meta_prueba)
        return buf.getvalue()

    def _a_expresion_z3_texto(self, f: Formula) -> str:
        if isinstance(f, Atomo):
            return f.letra
        if isinstance(f, Negacion):
            return f"Not({self._a_expresion_z3_texto(f.sub)})"
        if isinstance(f, Conjuncion):
            return f"And({self._a_expresion_z3_texto(f.izq)}, {self._a_expresion_z3_texto(f.der)})"
        if isinstance(f, Disyuncion):
            return f"Or({self._a_expresion_z3_texto(f.izq)}, {self._a_expresion_z3_texto(f.der)})"
        if isinstance(f, Implicacion):
            return f"Implies({self._a_expresion_z3_texto(f.izq)}, {self._a_expresion_z3_texto(f.der)})"
        if isinstance(f, Bicondicional):
            return f"({self._a_expresion_z3_texto(f.izq)} == {self._a_expresion_z3_texto(f.der)})"
        return str(f)

    def _mostrar_equivalencia_z3(self):
        print("\n10. REPRESENTACIÓN EN CONSTANTES DE Z3 SOLVER:")
        letras = [a.letra for a in self.analizador.orden_atomos]
        for a in self.analizador.orden_atomos:
            print(f"   {a.letra} = Bool('{a.letra}')  # Constante booleana: «{a.significado}»")
        print("   s = Solver()")
        for etq, f in self.reglas:
            print(f"   s.add({self._a_expresion_z3_texto(f)})  # {etq}: {f}")

        if Z3_DISPONIBLE:
            constantes_z3 = {a.letra: Bool(a.letra) for a in self.analizador.orden_atomos}

            def _construir_z3(f: Formula):
                if isinstance(f, Atomo):
                    return constantes_z3[f.letra]
                if isinstance(f, Negacion):
                    return Z3Not(_construir_z3(f.sub))
                if isinstance(f, Conjuncion):
                    return Z3And(_construir_z3(f.izq), _construir_z3(f.der))
                if isinstance(f, Disyuncion):
                    return Z3Or(_construir_z3(f.izq), _construir_z3(f.der))
                if isinstance(f, Implicacion):
                    return Z3Implies(_construir_z3(f.izq), _construir_z3(f.der))
                if isinstance(f, Bicondicional):
                    return _construir_z3(f.izq) == _construir_z3(f.der)

            s = Solver()
            for _, f in self.reglas:
                s.add(_construir_z3(f))
            if s.check() == sat:
                m = s.model()
                vals = [
                    f"{l} = {'V' if str(m.eval(constantes_z3[l], model_completion=True)) == 'True' else 'F'}"
                    for l in letras
                ]
                print(f"   -> Verificación Z3 (sat): {', '.join(vals)}")
            else:
                print("   -> Verificación Z3 (unsat): Base de conocimiento insatisfacible.")


# =============================================================================
# 8. INTERFAZ GRÁFICA INTERACTIVA (TKINTER GUI) - 3ER PARCIAL
# =============================================================================

CASOS_PREDEFINIDOS = {
    "Caso 1: Video (Mínimo)": (
        [
            "Si es de día, entonces voy a trabajar",
            "Si llueve, entonces no voy a trabajar",
            "Es de día",
        ],
        "¿voy a trabajar?",
    ),
    "Caso 2: Cadena (Graduación)": (
        [
            "Si estudio, entonces apruebo lógica",
            "Si apruebo lógica, entonces avanzo de semestre",
            "Si avanzo de semestre, entonces me gradúo",
            "Estudio y no repruebo",
        ],
        "¿me gradúo?",
    ),
    "Caso 3: Diagnóstico Médico": (
        [
            "Si tiene fiebre y tiene tos, entonces tiene gripe",
            "Si toma medicamento, entonces no tiene gripe",
            "Tiene fiebre y tiene tos",
        ],
        "¿tiene gripe?",
    ),
    "Caso 4: Insatisfacible": (
        [
            "Si es de día, entonces voy a trabajar",
            "Si llueve, entonces no voy a trabajar",
            "Es de día y llueve",
        ],
        "¿voy a trabajar?",
    ),
}


def lanzar_interfaz_grafica() -> bool:
    try:
        import tkinter as tk
        from tkinter import ttk, messagebox
    except ImportError:
        return False

    try:
        root = tk.Tk()
    except Exception:
        return False

    gestor_memoria = GestorMemoriaReciente(max_items=MAX_MEMORIA_NODOS)
    voz = InterfazVoz()
    ultimo_texto_voz = ["Bienvenido al sistema experto. Presiona evaluar o dicta una regla."]

    root.title("Sistema Experto (3er Parcial) - Adelante, Atrás, Voz, Árbol Semántico y Z3")
    root.geometry("1380x880")
    root.minsize(1100, 740)
    root.configure(bg="#0f172a")

    estilo = ttk.Style(root)
    try:
        estilo.theme_use("clam")
    except Exception:
        pass

    BG_DARK = "#0f172a"
    BG_PANEL = "#1e293b"
    BG_CARD = "#334155"
    FG_TEXT = "#f8fafc"
    FG_MUTED = "#cbd5e1"
    ACCENT = "#38bdf8"
    GREEN = "#22c55e"
    RED = "#ef4444"

    estilo.configure("TFrame", background=BG_DARK)
    estilo.configure("Panel.TFrame", background=BG_PANEL)
    estilo.configure(
        "TLabel", background=BG_PANEL, foreground=FG_TEXT, font=("Segoe UI", 10)
    )
    estilo.configure(
        "Header.TLabel",
        background=BG_DARK,
        foreground=ACCENT,
        font=("Segoe UI", 14, "bold"),
    )
    estilo.configure(
        "SubHeader.TLabel",
        background=BG_PANEL,
        foreground=ACCENT,
        font=("Segoe UI", 10, "bold"),
    )
    estilo.configure(
        "Treeview",
        background="#0f172a",
        foreground=FG_TEXT,
        fieldbackground="#0f172a",
        rowheight=24,
        font=("Consolas", 10),
    )
    estilo.configure(
        "Treeview.Heading",
        background=BG_CARD,
        foreground=FG_TEXT,
        font=("Segoe UI", 9, "bold"),
    )
    estilo.map("Treeview", background=[("selected", "#0284c7")])

    # Encabezado superior
    header_frame = ttk.Frame(root)
    header_frame.pack(fill=tk.X, padx=16, pady=(10, 4))

    ttk.Label(
        header_frame,
        text="🧠 Sistema Experto 3er Parcial — Encadenamiento Adelante, Atrás, Voz y Árbol Semántico",
        style="Header.TLabel",
    ).pack(side=tk.LEFT)

    badges_frame = ttk.Frame(header_frame)
    badges_frame.pack(side=tk.RIGHT)

    lbl_voz_status = tk.Label(
        badges_frame,
        text=voz.estado_texto(),
        bg="#1e3a8a" if (voz.disponible_stt and voz.disponible_tts) else "#475569",
        fg="#ffffff",
        font=("Segoe UI", 9, "bold"),
        padx=10,
        pady=4,
    )
    lbl_voz_status.pack(side=tk.LEFT, padx=(0, 6))

    estado_z3_txt = "Z3 Solver: ACTIVO ✓" if Z3_DISPONIBLE else "Z3 Solver: Simbólico"
    lbl_z3 = tk.Label(
        badges_frame,
        text=estado_z3_txt,
        bg="#065f46" if Z3_DISPONIBLE else "#475569",
        fg="#ffffff",
        font=("Segoe UI", 9, "bold"),
        padx=10,
        pady=4,
    )
    lbl_z3.pack(side=tk.LEFT)

    # Contenedor principal dividido
    paned = tk.PanedWindow(
        root, orient=tk.HORIZONTAL, bg=BG_DARK, sashwidth=6, bd=0
    )
    paned.pack(fill=tk.BOTH, expand=True, padx=16, pady=(4, 12))

    panel_izq = ttk.Frame(paned, style="Panel.TFrame", padding=12)
    panel_der = ttk.Frame(paned, style="Panel.TFrame", padding=12)
    paned.add(panel_izq, width=490)
    paned.add(panel_der, width=850)

    # -------------------------------------------------------------------------
    # PANEL IZQUIERDO: ENTRADA, ENCADENAMIENTO ATRÁS, VOZ Y TABLAS
    # -------------------------------------------------------------------------
    ttk.Label(
        panel_izq,
        text="1. Reglas y Hechos en Español (1 por línea):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(0, 2))

    lbl_ayuda = tk.Label(
        panel_izq,
        text="Conectivos: «y» (∧), «o» (∨), «no» (¬), «si... entonces» (→), «si y solo si» (↔)",
        bg=BG_PANEL,
        fg=FG_MUTED,
        font=("Segoe UI", 9),
        anchor="w",
    )
    lbl_ayuda.pack(fill=tk.X, pady=(0, 4))

    txt_entrada = tk.Text(
        panel_izq,
        height=6,
        bg="#090d16",
        fg="#f8fafc",
        insertbackground="#38bdf8",
        font=("Consolas", 10),
        relief=tk.FLAT,
        padx=8,
        pady=6,
        wrap=tk.WORD,
    )
    txt_entrada.pack(fill=tk.X, pady=(0, 6))

    # Meta para Encadenamiento hacia Atrás
    ttk.Label(
        panel_izq,
        text="2. Meta / Pregunta (Encadenamiento hacia Atrás):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 2))

    frame_meta = tk.Frame(panel_izq, bg=BG_PANEL)
    frame_meta.pack(fill=tk.X, pady=(0, 6))

    entry_meta = tk.Entry(
        frame_meta,
        bg="#090d16",
        fg="#f8fafc",
        insertbackground="#38bdf8",
        font=("Consolas", 11),
        relief=tk.FLAT,
    )
    entry_meta.pack(side=tk.LEFT, fill=tk.X, expand=True, ipady=5, padx=(0, 6))

    btn_probar_meta = tk.Button(
        frame_meta,
        text="◀ Probar Meta",
        bg="#7c3aed",
        fg="#ffffff",
        activebackground="#6d28d9",
        activeforeground="#ffffff",
        font=("Segoe UI", 9, "bold"),
        relief=tk.FLAT,
        padx=10,
        pady=5,
        cursor="hand2",
    )
    btn_probar_meta.pack(side=tk.RIGHT)

    # Botón Principal de Ejecución
    btn_evaluar = tk.Button(
        panel_izq,
        text="▶  EVALUAR BASE (ADELANTE + ATRÁS + ÁRBOL + Z3)",
        bg="#0284c7",
        fg="#ffffff",
        activebackground="#0369a1",
        activeforeground="#ffffff",
        font=("Segoe UI", 10, "bold"),
        relief=tk.FLAT,
        pady=7,
        cursor="hand2",
    )
    btn_evaluar.pack(fill=tk.X, pady=(0, 6))

    # Controles de Interfaz de Voz
    ttk.Label(
        panel_izq,
        text="🎤 Interfaz de Voz (Micrófono y Lectura en Voz Alta):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 3))

    frame_voz = tk.Frame(panel_izq, bg=BG_PANEL)
    frame_voz.pack(fill=tk.X, pady=(0, 6))

    btn_voz_regla = tk.Button(
        frame_voz,
        text="🎤 Dictar Regla/Hecho",
        bg="#0f766e",
        fg="#ffffff",
        activebackground="#115e59",
        activeforeground="#ffffff",
        font=("Segoe UI", 9, "bold"),
        relief=tk.FLAT,
        pady=5,
        cursor="hand2",
    )
    btn_voz_meta = tk.Button(
        frame_voz,
        text="🎤 Preguntar Meta",
        bg="#6d28d9",
        fg="#ffffff",
        activebackground="#5b21b6",
        activeforeground="#ffffff",
        font=("Segoe UI", 9, "bold"),
        relief=tk.FLAT,
        pady=5,
        cursor="hand2",
    )
    btn_voz_leer = tk.Button(
        frame_voz,
        text="🔊 Leer Respuesta",
        bg="#b45309",
        fg="#ffffff",
        activebackground="#92400e",
        activeforeground="#ffffff",
        font=("Segoe UI", 9, "bold"),
        relief=tk.FLAT,
        pady=5,
        cursor="hand2",
    )
    btn_voz_regla.grid(row=0, column=0, sticky="ew", padx=2)
    btn_voz_meta.grid(row=0, column=1, sticky="ew", padx=2)
    btn_voz_leer.grid(row=0, column=2, sticky="ew", padx=2)
    frame_voz.columnconfigure(0, weight=1)
    frame_voz.columnconfigure(1, weight=1)
    frame_voz.columnconfigure(2, weight=1)

    # Botones de Casos Predefinidos
    frame_presets = tk.Frame(panel_izq, bg=BG_PANEL)
    frame_presets.pack(fill=tk.X, pady=(0, 6))

    def cargar_preset(lineas: List[str], meta_def: str = "¿voy a trabajar?"):
        txt_entrada.delete("1.0", tk.END)
        txt_entrada.insert(tk.END, "\n".join(lineas))
        entry_meta.delete(0, tk.END)
        entry_meta.insert(0, meta_def)
        ejecutar_analisis()

    for idx_p, (nombre_caso, (lineas_caso, meta_caso)) in enumerate(CASOS_PREDEFINIDOS.items()):
        r, c = divmod(idx_p, 2)
        b = tk.Button(
            frame_presets,
            text=nombre_caso,
            bg=BG_CARD,
            fg=FG_TEXT,
            activebackground="#475569",
            activeforeground="#ffffff",
            font=("Segoe UI", 9),
            relief=tk.FLAT,
            padx=5,
            pady=4,
            cursor="hand2",
            command=lambda l=lineas_caso, m=meta_caso: cargar_preset(l, m),
        )
        b.grid(row=r, column=c, sticky="ew", padx=2, pady=2)
    frame_presets.columnconfigure(0, weight=1)
    frame_presets.columnconfigure(1, weight=1)

    # Memoria de las Últimas 3 Evaluaciones
    ttk.Label(
        panel_izq,
        text="🧠 Memoria de Últimas 3 Evaluaciones (clic para restaurar):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 2))

    frame_botones_memoria = tk.Frame(panel_izq, bg=BG_PANEL)
    frame_botones_memoria.pack(fill=tk.X, pady=(0, 6))

    botones_memoria: List[tk.Button] = []
    for i in range(MAX_MEMORIA_NODOS):
        bm = tk.Button(
            frame_botones_memoria,
            text=f"Memoria #{i + 1}: (vacía)",
            bg="#1e1b4b",
            fg="#c7d2fe",
            activebackground="#312e81",
            activeforeground="#ffffff",
            font=("Consolas", 9),
            relief=tk.FLAT,
            anchor="w",
            padx=8,
            pady=3,
            cursor="hand2",
        )
        bm.pack(fill=tk.X, pady=2)
        botones_memoria.append(bm)

    # Tabla de Átomos
    ttk.Label(
        panel_izq,
        text="3. Tabla de Átomos Detectados:",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 2))

    tabla_atomos = ttk.Treeview(
        panel_izq, columns=("letra", "significado"), show="headings", height=5
    )
    tabla_atomos.heading("letra", text="Símbolo")
    tabla_atomos.heading("significado", text="Proposición Simple (Significado)")
    tabla_atomos.column("letra", width=70, anchor=tk.CENTER)
    tabla_atomos.column("significado", width=350, anchor=tk.W)
    tabla_atomos.pack(fill=tk.BOTH, expand=True)

    # -------------------------------------------------------------------------
    # PANEL DERECHO: PESTAÑAS DE ENCADENAMIENTO ADELANTE, ATRÁS, ÁRBOL Y Z3
    # -------------------------------------------------------------------------
    lbl_resultado = tk.Label(
        panel_der,
        text="Resultado de Inferencia",
        bg=BG_CARD,
        fg=FG_TEXT,
        font=("Segoe UI", 10, "bold"),
        padx=12,
        pady=7,
        anchor="w",
        justify=tk.LEFT,
    )
    lbl_resultado.pack(fill=tk.X, pady=(0, 4))

    lbl_inspector_memoria = tk.Label(
        panel_der,
        text="🧠 Memoria de Nodos: haz clic en un nodo del árbol para ver sus últimos 3 nodos anteriores.",
        bg="#1e1b4b",
        fg="#e0e7ff",
        font=("Consolas", 9, "bold"),
        padx=12,
        pady=5,
        anchor="w",
        justify=tk.LEFT,
    )
    lbl_inspector_memoria.pack(fill=tk.X, pady=(0, 6))

    notebook = ttk.Notebook(panel_der)
    notebook.pack(fill=tk.BOTH, expand=True)

    tab_encadenamientos = ttk.Frame(notebook, style="Panel.TFrame", padding=10)
    tab_lienzo = ttk.Frame(notebook, style="Panel.TFrame")
    tab_texto = ttk.Frame(notebook, style="Panel.TFrame")

    notebook.add(tab_encadenamientos, text="  ⚡ Encadenamientos (Adelante y Atrás)  ")
    notebook.add(tab_lienzo, text="  🌳 Árbol Semántico (2D)  ")
    notebook.add(tab_texto, text="  📄 Reporte Completo + Z3  ")

    # Pestaña 1: Encadenamiento hacia Adelante y hacia Atrás lado a lado / apilados
    ttk.Label(
        tab_encadenamientos,
        text="▶ ENCADENAMIENTO HACIA ADELANTE (Orden de disparo de reglas y deducciones):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(0, 4))

    txt_adelante = tk.Text(
        tab_encadenamientos,
        height=11,
        bg="#090d16",
        fg="#e2e8f0",
        font=("Consolas", 10),
        relief=tk.FLAT,
        padx=10,
        pady=8,
        wrap=tk.WORD,
    )
    txt_adelante.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

    ttk.Label(
        tab_encadenamientos,
        text="◀ ENCADENAMIENTO HACIA ATRÁS (Demostración de Meta y Submetas):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(0, 4))

    txt_atras = tk.Text(
        tab_encadenamientos,
        height=11,
        bg="#090d16",
        fg="#e2e8f0",
        font=("Consolas", 10),
        relief=tk.FLAT,
        padx=10,
        pady=8,
        wrap=tk.WORD,
    )
    txt_atras.pack(fill=tk.BOTH, expand=True)

    # Pestaña 2: Lienzo del Árbol 2D (con zoom, ajuste a pantalla y arrastre)
    estado_zoom: Dict[str, object] = {"escala": 1.0, "raiz": None}

    barra_zoom = tk.Frame(tab_lienzo, bg="#111827", pady=4, padx=8)
    barra_zoom.pack(fill=tk.X)

    lbl_zoom = tk.Label(
        barra_zoom, text="Zoom: 100%", bg="#111827", fg="#94a3b8", font=("Segoe UI", 9, "bold")
    )
    lbl_zoom.pack(side=tk.LEFT, padx=(0, 8))

    frame_canvas = tk.Frame(tab_lienzo, bg="#090d16")
    frame_canvas.pack(fill=tk.BOTH, expand=True)

    scroll_y = ttk.Scrollbar(frame_canvas, orient=tk.VERTICAL)
    scroll_x = ttk.Scrollbar(frame_canvas, orient=tk.HORIZONTAL)
    canvas_arbol = tk.Canvas(
        frame_canvas,
        bg="#090d16",
        highlightthickness=0,
        yscrollcommand=scroll_y.set,
        xscrollcommand=scroll_x.set,
    )
    scroll_y.config(command=canvas_arbol.yview)
    scroll_x.config(command=canvas_arbol.xview)
    scroll_y.pack(side=tk.RIGHT, fill=tk.Y)
    scroll_x.pack(side=tk.BOTTOM, fill=tk.X)
    canvas_arbol.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

    # Pestaña 3: Reporte completo + Z3
    txt_reporte = tk.Text(
        tab_texto,
        bg="#090d16",
        fg="#e2e8f0",
        font=("Consolas", 10),
        relief=tk.FLAT,
        padx=12,
        pady=12,
        wrap=tk.NONE,
    )
    scroll_rep_y = ttk.Scrollbar(tab_texto, orient=tk.VERTICAL, command=txt_reporte.yview)
    scroll_rep_x = ttk.Scrollbar(tab_texto, orient=tk.HORIZONTAL, command=txt_reporte.xview)
    txt_reporte.configure(yscrollcommand=scroll_rep_y.set, xscrollcommand=scroll_rep_x.set)
    scroll_rep_y.pack(side=tk.RIGHT, fill=tk.Y)
    scroll_rep_x.pack(side=tk.BOTTOM, fill=tk.X)
    txt_reporte.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

    def actualizar_panel_memoria_reciente():
        registros = gestor_memoria.obtener_ultimos_3()
        for i in range(MAX_MEMORIA_NODOS):
            btn = botones_memoria[i]
            if i < len(registros):
                reg = registros[i]
                f_txt = ", ".join(reg.get("formulas", []))
                n_txt = " -> ".join(reg.get("ultimos_3_nodos", []))
                etiqueta_btn = (
                    f"#{i + 1} [{reg.get('hora', '')}] {f_txt}  |  Últ. 3 nodos: {n_txt}"
                )
                if len(etiqueta_btn) > 64:
                    etiqueta_btn = etiqueta_btn[:61] + "..."
                oraciones_guardar = reg.get("oraciones", [])
                btn.configure(
                    text=etiqueta_btn,
                    state=tk.NORMAL,
                    command=lambda ors=oraciones_guardar: cargar_preset(ors, entry_meta.get().strip()),
                )
            else:
                btn.configure(text=f"Memoria #{i + 1}: (vacía)", state=tk.DISABLED)

    def _calcular_dimensiones_base(raiz: NodoArbol):
        dims: Dict[int, Tuple[int, int, int, int]] = {}
        GAP_H_BASE = 42
        GAP_V_BASE = 52

        def _medir_base(n: NodoArbol) -> Tuple[int, int, int, int]:
            textos = [f"Nodo N{n.id_nodo}"] + [it.texto_mostrar() for it in n.items]
            textos.append(f"Mem(3): {n.texto_memoria_anteriores()}")
            if n.es_hoja():
                textos.append(f"✕ ({n.motivo_cierre})" if n.cerrada else "◯ (Abierta)")
            max_chars = max((len(t) for t in textos), default=6)
            ancho_caja = max(155, max_chars * 8 + 28)
            alto_caja = len(textos) * 22 + 20

            if n.es_hoja():
                ancho_sub = ancho_caja
                alto_sub = alto_caja
            elif len(n.hijos) == 1:
                _, _, sub_h, alt_h = _medir_base(n.hijos[0])
                ancho_sub = max(ancho_caja, sub_h)
                alto_sub = alto_caja + GAP_V_BASE + alt_h
            else:
                _, _, sub_i, alt_i = _medir_base(n.hijos[0])
                _, _, sub_d, alt_d = _medir_base(n.hijos[1])
                ancho_sub = max(ancho_caja, sub_i + GAP_H_BASE + sub_d)
                alto_sub = alto_caja + GAP_V_BASE + max(alt_i, alt_d)
            dims[id(n)] = (ancho_caja, alto_caja, ancho_sub, alto_sub)
            return ancho_caja, alto_caja, ancho_sub, alto_sub

        _, _, ancho_total, alto_total = _medir_base(raiz)
        return dims, ancho_total, alto_total

    def dibujar_arbol_en_canvas(raiz: NodoArbol, auto_ajustar: bool = True):
        estado_zoom["raiz"] = raiz
        dims_base, ancho_base, alto_base = _calcular_dimensiones_base(raiz)

        if auto_ajustar:
            canvas_arbol.update_idletasks()
            w_vis = max(canvas_arbol.winfo_width(), 640)
            h_vis = max(canvas_arbol.winfo_height(), 420)
            escala_fit = min((w_vis - 40) / max(ancho_base, 1), (h_vis - 40) / max(alto_base, 1), 1.0)
            estado_zoom["escala"] = max(0.30, round(escala_fit, 2))

        escala = float(estado_zoom["escala"])
        lbl_zoom.configure(text=f"Zoom: {int(round(escala * 100))}%")
        canvas_arbol.delete("all")

        GAP_H = max(10, int(round(42 * escala)))
        GAP_V = max(14, int(round(52 * escala)))
        dims_esc: Dict[int, Tuple[int, int, int]] = {}

        def _escalar_dims(n: NodoArbol) -> Tuple[int, int, int]:
            ab, hb, _, _ = dims_base[id(n)]
            ac = max(55, int(round(ab * escala)))
            hc = max(36, int(round(hb * escala)))
            if n.es_hoja():
                asub = ac
            elif len(n.hijos) == 1:
                _, _, sub_h = _escalar_dims(n.hijos[0])
                asub = max(ac, sub_h)
            else:
                _, _, sub_i = _escalar_dims(n.hijos[0])
                _, _, sub_d = _escalar_dims(n.hijos[1])
                asub = max(ac, sub_i + GAP_H + sub_d)
            dims_esc[id(n)] = (ac, hc, asub)
            return ac, hc, asub

        _, _, ancho_total_arbol = _escalar_dims(raiz)
        canvas_arbol.update_idletasks()
        w_vis = max(canvas_arbol.winfo_width(), 640)
        ancho_lienzo = max(w_vis, ancho_total_arbol + int(round(80 * escala)))
        alturas_max = [0]

        def _fsize(base_pt: int) -> int:
            return max(5, int(round(base_pt * escala)))

        def mostrar_memoria_nodo(nodo_sel: NodoArbol):
            lbl_inspector_memoria.configure(
                text=(
                    f"🧠 Inspector de {nodo_sel.resumen_corto()}  |  "
                    f"Últimos 3 nodos anteriores: {nodo_sel.texto_memoria_anteriores()}"
                )
            )

        def _dibujar_subarbol(n: NodoArbol, x_centro: int, y_top: int):
            ancho_caja, alto_caja, _ = dims_esc[id(n)]
            x1 = x_centro - ancho_caja // 2
            x2 = x_centro + ancho_caja // 2
            y2 = y_top + alto_caja
            alturas_max[0] = max(alturas_max[0], y2 + max(20, int(round(45 * escala))))
            grosor = max(1, int(round(2 * escala)))

            if len(n.hijos) == 1:
                h = n.hijos[0]
                y_hijo = y2 + GAP_V
                canvas_arbol.create_line(x_centro, y2, x_centro, y_hijo, fill="#94a3b8", width=grosor)
                _dibujar_subarbol(h, x_centro, y_hijo)
            elif len(n.hijos) == 2:
                h_izq, h_der = n.hijos[0], n.hijos[1]
                _, _, sub_i = dims_esc[id(h_izq)]
                _, _, sub_d = dims_esc[id(h_der)]
                ancho_ambos = sub_i + GAP_H + sub_d
                x_inicio = x_centro - ancho_ambos // 2
                x_izq = x_inicio + sub_i // 2
                x_der = x_inicio + sub_i + GAP_H + sub_d // 2
                y_hijo = y2 + GAP_V
                y_medio = y2 + GAP_V // 2
                canvas_arbol.create_line(x_centro, y2, x_centro, y_medio, fill="#38bdf8", width=grosor)
                canvas_arbol.create_line(x_izq, y_medio, x_der, y_medio, fill="#38bdf8", width=grosor)
                canvas_arbol.create_line(x_izq, y_medio, x_izq, y_hijo, fill="#38bdf8", width=grosor)
                canvas_arbol.create_line(x_der, y_medio, x_der, y_hijo, fill="#38bdf8", width=grosor)
                _dibujar_subarbol(h_izq, x_izq, y_hijo)
                _dibujar_subarbol(h_der, x_der, y_hijo)

            borde_color = "#475569"
            fondo_caja = "#1e293b"
            if n.es_hoja():
                borde_color = RED if n.cerrada else GREEN
                fondo_caja = "#2a1215" if n.cerrada else "#0d2818"

            tag_nodo = f"nodo_{n.id_nodo}"
            canvas_arbol.create_rectangle(
                x1, y_top, x2, y2, fill=fondo_caja, outline=borde_color, width=grosor, tags=(tag_nodo,)
            )
            y_cursor = y_top + max(8, int(round(15 * escala)))
            canvas_arbol.create_text(
                x_centro, y_cursor, text=f"[Nodo N{n.id_nodo}]",
                fill="#94a3b8", font=("Consolas", _fsize(9), "bold"), tags=(tag_nodo,)
            )
            y_cursor += max(10, int(round(20 * escala)))
            for it in n.items:
                pref = f"{it.etiqueta}: " if it.etiqueta else ""
                texto_f = f"{pref}{it.formula}" + ("  ✓" if it.aplicada else "")
                canvas_arbol.create_text(
                    x_centro, y_cursor, text=texto_f,
                    fill="#bae6fd" if it.aplicada else "#f8fafc",
                    font=("Consolas", _fsize(11), "bold"), tags=(tag_nodo,)
                )
                y_cursor += max(11, int(round(22 * escala)))
            canvas_arbol.create_text(
                x_centro, y_cursor, text=f"Mem(3): {n.texto_memoria_anteriores()}",
                fill="#a5b4fc", font=("Consolas", _fsize(8)), tags=(tag_nodo,)
            )
            y_cursor += max(10, int(round(20 * escala)))
            if n.es_hoja():
                canvas_arbol.create_text(
                    x_centro, y_cursor,
                    text=f"✕ ({n.motivo_cierre})" if n.cerrada else "◯ (Rama Abierta)",
                    fill="#f87171" if n.cerrada else "#4ade80",
                    font=("Segoe UI", _fsize(10), "bold"), tags=(tag_nodo,)
                )
            canvas_arbol.tag_bind(
                tag_nodo, "<Button-1>", lambda _e, nodo_actual=n: mostrar_memoria_nodo(nodo_actual)
            )

        _dibujar_subarbol(raiz, ancho_lienzo // 2, max(16, int(round(30 * escala))))
        canvas_arbol.configure(scrollregion=(0, 0, ancho_lienzo, alturas_max[0]))

    def _cambiar_zoom(factor: Optional[float] = None, escala_fija: Optional[float] = None, ajustar: bool = False):
        raiz_cur = estado_zoom.get("raiz")
        if raiz_cur is None:
            return
        if ajustar:
            dibujar_arbol_en_canvas(raiz_cur, auto_ajustar=True)  # type: ignore[arg-type]
            return
        nueva = escala_fija if escala_fija is not None else float(estado_zoom["escala"]) * (factor or 1.0)
        estado_zoom["escala"] = max(0.25, min(2.0, round(nueva, 2)))
        dibujar_arbol_en_canvas(raiz_cur, auto_ajustar=False)  # type: ignore[arg-type]

    for txt_btn, cmd_btn in [
        ("🔍- Alejar", lambda: _cambiar_zoom(factor=0.85)),
        ("🔍+ Acercar", lambda: _cambiar_zoom(factor=1.18)),
        ("100%", lambda: _cambiar_zoom(escala_fija=1.0)),
        ("⛶ Ajustar todo", lambda: _cambiar_zoom(ajustar=True)),
    ]:
        tk.Button(
            barra_zoom, text=txt_btn, command=cmd_btn,
            bg="#1e293b", fg="#e2e8f0", relief=tk.FLAT, padx=8, pady=2,
            font=("Segoe UI", 8, "bold"), cursor="hand2"
        ).pack(side=tk.LEFT, padx=3)

    tk.Label(
        barra_zoom,
        text="Rueda del mouse: Zoom  |  Clic y arrastrar: Mover lienzo",
        bg="#111827", fg="#64748b", font=("Segoe UI", 8)
    ).pack(side=tk.RIGHT)

    def _on_mousewheel_zoom(event):
        if getattr(event, "delta", 0) > 0 or getattr(event, "num", 0) == 4:
            _cambiar_zoom(factor=1.12)
        elif getattr(event, "delta", 0) < 0 or getattr(event, "num", 0) == 5:
            _cambiar_zoom(factor=0.89)

    canvas_arbol.bind("<MouseWheel>", _on_mousewheel_zoom)
    canvas_arbol.bind("<Button-4>", _on_mousewheel_zoom)
    canvas_arbol.bind("<Button-5>", _on_mousewheel_zoom)
    canvas_arbol.bind("<ButtonPress-1>", lambda e: canvas_arbol.scan_mark(e.x, e.y))
    canvas_arbol.bind("<B1-Motion>", lambda e: canvas_arbol.scan_dragto(e.x, e.y, gain=1))

    def ejecutar_analisis(hablar_al_final: bool = False):
        contenido = txt_entrada.get("1.0", tk.END).strip()
        lineas = [l.strip() for l in contenido.splitlines() if l.strip()]
        if not lineas:
            messagebox.showwarning("Entrada vacía", "Escribe al menos una regla o hecho.")
            return

        meta_str = entry_meta.get().strip()
        sistema = SistemaReglasSemantico("Evaluación Interactiva (3er Parcial)")
        sistema.cargar_reglas(lineas)
        reporte = sistema.obtener_reporte_texto(meta_prueba=meta_str or None)
        print(reporte)

        # Tabla de átomos
        for item in tabla_atomos.get_children():
            tabla_atomos.delete(item)
        for atomo in sistema.analizador.orden_atomos:
            tabla_atomos.insert("", tk.END, values=(atomo.letra, atomo.significado))

        # Encadenamiento hacia Adelante
        res_ad = sistema.ejecutar_encadenamiento_adelante()
        txt_adelante.delete("1.0", tk.END)
        txt_adelante.insert(tk.END, "ORDEN DE DISPARO DE REGLAS Y HECHOS DEDUCIDOS:\n\n")
        for idx_p, p_txt in enumerate(res_ad.pasos_disparo, 1):
            txt_adelante.insert(tk.END, f"  {idx_p}. {p_txt}\n")
        if res_ad.contradiccion:
            txt_adelante.insert(tk.END, f"\n  ✕ ALERTA: {res_ad.contradiccion}\n")
        else:
            txt_adelante.insert(tk.END, "\nCONCLUSIONES FINALES (ESTADO DE LOS ÁTOMOS):\n")
            for a in sistema.analizador.orden_atomos:
                if a.letra in res_ad.hechos_finales:
                    v_txt = "VERDADERO (V)" if res_ad.hechos_finales[a.letra] else "FALSO (F)"
                    txt_adelante.insert(tk.END, f"  • {a.letra} = {v_txt:<14} → «{a.significado}»\n")
                else:
                    txt_adelante.insert(tk.END, f"  • {a.letra} = INDETERMINADO → «{a.significado}»\n")

        # Encadenamiento hacia Atrás
        txt_atras.delete("1.0", tk.END)
        texto_voz_final = res_ad.resumen_voz
        if meta_str:
            res_at = sistema.ejecutar_encadenamiento_atras(meta_str)
            estado_m = (
                "✓ META DEMOSTRADA"
                if res_at.demostrada
                else ("✕ META REFUTADA (se demuestra lo contrario)" if res_at.refutada else "✕ NO SE PUEDE DEMOSTRAR")
            )
            txt_atras.insert(
                tk.END,
                f"META CONSULTADA: «{meta_str}»   |   SÍMBOLO: {res_at.meta_formula}\n"
                f"DICTAMEN: {estado_m}\n\n"
                "CADENA DE JUSTIFICACIÓN (REGLAS Y SUBMETAS):\n",
            )
            for lin in res_at.cadena_justificacion:
                txt_atras.insert(tk.END, f"  {lin}\n")
            texto_voz_final = f"{res_at.resumen_voz} {res_ad.resumen_voz}"
        else:
            txt_atras.insert(
                tk.END,
                "Escribe o dicta una meta arriba (ej. '¿voy a trabajar?') y presiona '◀ Probar Meta'.\n",
            )

        ultimo_texto_voz[0] = texto_voz_final

        # Memoria de nodos y resumen del árbol
        assert sistema.constructor is not None
        ult_3 = [n.resumen_corto() for n in sistema.constructor.ultimos_3_nodos_creados]
        lbl_inspector_memoria.configure(
            text=f"🧠 Últimos 3 nodos generados: {' ➔ '.join(ult_3)}   (Clic en un nodo del árbol para ver sus 3 ancestros)"
        )

        satisfacible, n_cerradas, n_abiertas, modelos = sistema.obtener_resumen_modelos()
        if satisfacible:
            lista_mod = "   |   ".join(f"Modelo {i}: {m[0]}" for i, m in enumerate(modelos, 1))
            resumen_corto = f"SAT ({lista_mod})"
            lbl_resultado.configure(
                bg="#065f46", fg="#ffffff",
                text=f"✓ SATISFACIBLE ({n_cerradas} cerradas ✕, {n_abiertas} abierta ◯)  ➔  {lista_mod}",
            )
        else:
            resumen_corto = "INSATISFACIBLE"
            lbl_resultado.configure(
                bg="#7f1d1d", fg="#ffffff",
                text=f"✕ INSATISFACIBLE: Todas las ramas ({n_cerradas}) se cerraron por contradicción.",
            )

        gestor_memoria.registrar_ejecucion(
            oraciones=lineas,
            formulas=[f"{etq}: {form}" for etq, form in sistema.reglas],
            ultimos_3_nodos=ult_3,
            resumen_resultado=resumen_corto,
        )
        actualizar_panel_memoria_reciente()
        dibujar_arbol_en_canvas(sistema.constructor.raiz)

        txt_reporte.delete("1.0", tk.END)
        txt_reporte.insert(tk.END, reporte)

        if hablar_al_final:
            voz.hablar(ultimo_texto_voz[0])

    def solo_probar_meta(hablar_al_final: bool = False):
        meta_str = entry_meta.get().strip()
        if not meta_str:
            messagebox.showinfo("Meta vacía", "Escribe o dicta una meta (ej. ¿voy a trabajar?).")
            return
        ejecutar_analisis(hablar_al_final=hablar_al_final)
        notebook.select(tab_encadenamientos)

    # Acciones de los botones de voz con pulsador Iniciar / Terminar dictado
    modo_grabacion = {"activo": None}

    def _restaurar_botones_voz():
        modo_grabacion["activo"] = None
        btn_voz_regla.configure(
            text="🎤 Dictar Regla/Hecho", bg="#0f766e", activebackground="#115e59", state=tk.NORMAL
        )
        btn_voz_meta.configure(
            text="🎤 Preguntar Meta", bg="#6d28d9", activebackground="#5b21b6", state=tk.NORMAL
        )
        btn_voz_leer.configure(state=tk.NORMAL)
        lbl_voz_status.configure(
            text=voz.estado_texto(),
            bg="#1e3a8a" if (voz.disponible_stt and voz.disponible_tts) else "#475569",
        )

    def accion_dictar_regla():
        if modo_grabacion["activo"] == "regla":
            btn_voz_regla.configure(text="⏳ Transcribiendo...", state=tk.DISABLED)
            lbl_voz_status.configure(text="⏳ Procesando audio...", bg="#b45309")

            def _worker_stop():
                ok, res = voz.detener_grabacion_y_transcribir(separar_por_pausas=True)
                def _ui():
                    _restaurar_botones_voz()
                    if ok:
                        txt_entrada.delete("1.0", tk.END)
                        txt_entrada.insert(tk.END, res)
                        voz.hablar("Reglas registradas.")
                    else:
                        messagebox.showwarning("Interfaz de Voz", res)
                root.after(0, _ui)

            threading.Thread(target=_worker_stop, daemon=True).start()
            return

        if voz.puede_grabar_manual():
            ok, msg = voz.iniciar_grabacion_manual()
            if not ok:
                messagebox.showwarning("Interfaz de Voz", msg)
                return
            modo_grabacion["activo"] = "regla"
            btn_voz_regla.configure(
                text="⏹ Terminar dictado", bg="#dc2626", activebackground="#b91c1c"
            )
            btn_voz_meta.configure(state=tk.DISABLED)
            btn_voz_leer.configure(state=tk.DISABLED)
            lbl_voz_status.configure(
                text="🔴 Grabando regla... (clic en Terminar al acabar)", bg="#dc2626"
            )
            return

        # Respaldo automático si solo está PyAudio sin sounddevice
        lbl_voz_status.configure(text="🎤 Escuchando regla...", bg="#dc2626")
        def _worker():
            ok, res = voz.escuchar_espanol(phrase_time_limit=45)
            def _ui():
                _restaurar_botones_voz()
                if ok:
                    texto_formateado = InterfazVoz.formatear_dictado_voz(res)
                    txt_entrada.delete("1.0", tk.END)
                    txt_entrada.insert(tk.END, texto_formateado)
                    voz.hablar(f"Regla registrada: {res}")
                else:
                    messagebox.showwarning("Interfaz de Voz", res)
            root.after(0, _ui)

        threading.Thread(target=_worker, daemon=True).start()

    def accion_dictar_meta():
        if modo_grabacion["activo"] == "meta":
            btn_voz_meta.configure(text="⏳ Transcribiendo...", state=tk.DISABLED)
            lbl_voz_status.configure(text="⏳ Procesando pregunta...", bg="#b45309")

            def _worker_stop():
                ok, res = voz.detener_grabacion_y_transcribir()
                def _ui():
                    _restaurar_botones_voz()
                    if ok:
                        entry_meta.delete(0, tk.END)
                        entry_meta.insert(0, res)
                        solo_probar_meta(hablar_al_final=True)
                    else:
                        messagebox.showwarning("Interfaz de Voz", res)
                root.after(0, _ui)

            threading.Thread(target=_worker_stop, daemon=True).start()
            return

        if voz.puede_grabar_manual():
            ok, msg = voz.iniciar_grabacion_manual()
            if not ok:
                messagebox.showwarning("Interfaz de Voz", msg)
                return
            modo_grabacion["activo"] = "meta"
            btn_voz_meta.configure(
                text="⏹ Terminar pregunta", bg="#dc2626", activebackground="#b91c1c"
            )
            btn_voz_regla.configure(state=tk.DISABLED)
            btn_voz_leer.configure(state=tk.DISABLED)
            lbl_voz_status.configure(
                text="🔴 Grabando meta... (clic en Terminar al acabar)", bg="#dc2626"
            )
            return

        # Respaldo automático si solo está PyAudio sin sounddevice
        lbl_voz_status.configure(text="🎤 Escuchando meta...", bg="#6d28d9")
        def _worker():
            ok, res = voz.escuchar_espanol(phrase_time_limit=20)
            def _ui():
                _restaurar_botones_voz()
                if ok:
                    entry_meta.delete(0, tk.END)
                    entry_meta.insert(0, res)
                    solo_probar_meta(hablar_al_final=True)
                else:
                    messagebox.showwarning("Interfaz de Voz", res)
            root.after(0, _ui)

        threading.Thread(target=_worker, daemon=True).start()

    def accion_leer_respuesta():
        ok, msg = voz.hablar(ultimo_texto_voz[0])
        if not ok:
            messagebox.showinfo("Síntesis de Voz", msg)

    btn_evaluar.configure(command=lambda: ejecutar_analisis(hablar_al_final=False))
    btn_probar_meta.configure(command=lambda: solo_probar_meta(hablar_al_final=False))
    btn_voz_regla.configure(command=accion_dictar_regla)
    btn_voz_meta.configure(command=accion_dictar_meta)
    btn_voz_leer.configure(command=accion_leer_respuesta)

    # Cargar caso mínimo por defecto al iniciar
    lineas_init, meta_init = CASOS_PREDEFINIDOS["Caso 1: Video (Mínimo)"]
    cargar_preset(lineas_init, meta_init)

    root.mainloop()
    return True


# =============================================================================
# 9. CASOS DE PRUEBA EN CONSOLA Y MODO INTERACTIVO CON VOZ/TEXTO
# =============================================================================

def ejecutar_casos_consola():
    for nombre, (reglas, meta) in CASOS_PREDEFINIDOS.items():
        sis = SistemaReglasSemantico(nombre)
        sis.cargar_reglas(reglas)
        sis.ejecutar_y_mostrar(meta_prueba=meta)


def modo_interactivo():
    print("\n" + "─" * 74)
    print(" MODO INTERACTIVO EN TERMINAL (3ER PARCIAL)")
    print(" (Escribe una regla o hecho por línea; ENTER vacío para continuar)")
    print("─" * 74)
    reglas_usuario = []
    while True:
        try:
            linea = input(f"Regla {len(reglas_usuario) + 1}: ").strip()
        except EOFError:
            break
        if not linea:
            break
        reglas_usuario.append(linea)

    if reglas_usuario:
        try:
            meta = input("Meta a demostrar (ej. ¿voy a trabajar?, o ENTER para omitir): ").strip()
        except EOFError:
            meta = ""
        sis = SistemaReglasSemantico("Base de Conocimiento del Usuario")
        sis.cargar_reglas(reglas_usuario)
        sis.ejecutar_y_mostrar(meta_prueba=meta or None)


if __name__ == "__main__":
    if "--consola" in sys.argv:
        ejecutar_casos_consola()
    elif "--interactivo" in sys.argv:
        modo_interactivo()
    else:
        abrio_gui = lanzar_interfaz_grafica()
        if not abrio_gui:
            ejecutar_casos_consola()
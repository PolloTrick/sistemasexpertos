"""
Práctica de Sistemas Expertos y Lógica I:
 Traductor de Lenguaje Natural, Árboles Semánticos y Constantes Z3
 (Con Interfaz Gráfica Integrada para VS Code + Memoria de Últimos 3 Nodos)
=============================================================================
Basado en la metodología de Árboles Semánticos (Tableaux) de la Prof.ª Yolanda
Torres Falcón (Lógica I) y modelado simbólico con constantes booleanas (Z3).

Cómo usar en VS Code:
---------------------
- Presiona el botón '▶ Run Python File' arriba a la derecha en VS Code (o F5).
  Se abrirá automáticamente la Interfaz Gráfica Interactiva (GUI).
- Si deseas usarlo únicamente por terminal de texto, ejecuta:
  python sistema_experto_z3.py --consola
"""

from collections import deque
import io
import json
import os
import re
import sys
import unicodedata
from contextlib import redirect_stdout
from dataclasses import dataclass, field
from datetime import datetime
from typing import Deque, Dict, List, Optional, Tuple

# Importación protegida de Z3 Solver (sin advertencias de Pylance si no está instalado)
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
            cons = t[m_impl.end()].strip(" ,")
            return Implicacion(self.parsear_oracion(ant), self.parsear_oracion(cons))

        # Condicional invertido: «A si B» (cuando no es «si y solo si»)
        m_si_inv = self._buscar_fuera_de_parentesis(t, r",?\s+\bsi\s+")
        if m_si_inv:
            cons = t[:m_si_inv.start()].strip(" ,")
            ant = t[m_si_inv.end()].strip(" ,")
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
    # Memoria explícita de los últimos 3 nodos anteriores en la rama (maxlen=3)
    memoria_nodos_anteriores: Deque["NodoArbol"] = field(
        default_factory=lambda: deque(maxlen=MAX_MEMORIA_NODOS)
    )

    def es_hoja(self) -> bool:
        return len(self.hijos) == 0

    def resumen_corto(self) -> str:
        formulas_str = ", ".join(str(it.formula) for it in self.items)
        return f"N{self.id_nodo}[{formulas_str}]"

    def texto_memoria_anteriores(self) -> str:
        """Devuelve la cadena que describe los últimos 3 nodos anteriores."""
        if not self.memoria_nodos_anteriores:
            return "Sin nodos previos (Raíz)"
        return " ➔ ".join(n.resumen_corto() for n in self.memoria_nodos_anteriores)


class ConstructorArbolSemantico:
    """
    Construye el árbol semántico siguiendo las reglas de expansión α (1 rama)
    y β (2 ramas) de Lógica I, registrando en cada nodo la memoria de sus
    últimos 3 nodos anteriores y manteniendo una cola global de los últimos
    3 nodos expandidos/creados.
    """

    def __init__(self, reglas: List[Tuple[str, Formula]], orden_atomos: List[Atomo]):
        self.reglas_iniciales = reglas
        self.orden_atomos = orden_atomos
        self.pasos_ejecucion: List[str] = []
        self._contador_nodos = 0
        # Memoria global de los últimos 3 nodos generados en el árbol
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
        # Construir la memoria deslizante de los últimos 3 nodos anteriores (ancestros)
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

    # -------------------------------------------------------------------------
    # VISUALIZACIÓN 2D DEL ÁRBOL SEMÁNTICO EN CONSOLA
    # -------------------------------------------------------------------------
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
# 4. GESTOR DE MEMORIA PERSISTENTE (ÚLTIMOS 3 ÁRBOLES / CONSULTAS)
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
        # Si la misma consulta ya estaba en memoria, actualizarla al frente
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
        """Devuelve la lista del más reciente al más antiguo (máximo 3)."""
        return list(reversed(self.historial))


# =============================================================================
# 5. INTEGRACIÓN Y REPORTE COMPLETO DEL SISTEMA DE REGLAS
# =============================================================================

class SistemaReglasSemantico:
    """
    Integra el analizador en español, la tabla de átomos, el árbol semántico
    con memoria de los últimos 3 nodos y la conversión a constantes Z3.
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

    def ejecutar_y_mostrar(self):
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

        print("\n4. APLICACIÓN DE REGLAS DE EXPANSIÓN:")
        if constructor.pasos_ejecucion:
            for paso in constructor.pasos_ejecucion:
                print(f"   - {paso}")
        else:
            print("   - Todas las fórmulas iniciales ya son literales simples.")

        print("\n5. VISUALIZACIÓN DEL ÁRBOL SEMÁNTICO:")
        print("   (Leyenda: ✓ = fórmula aplicada | ✕ = rama cerrada | ◯ = rama abierta)\n")
        print(constructor.renderizar_arbol_2d())

        # Sección nueva: Memoria de los últimos 3 nodos anteriores por cada nodo y últimos 3 creados
        print("\n6. MEMORIA DE NODOS (ÚLTIMOS 3 NODOS ANTERIORES POR NODO):")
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

        ultimos_3_global = " ➔ ".join(
            n.resumen_corto() for n in constructor.ultimos_3_nodos_creados
        )
        print(f"\n   • Cola de los últimos 3 nodos generados en el árbol: {ultimos_3_global}")

        satisfacible, n_cerradas, n_abiertas, modelos = self.obtener_resumen_modelos()

        print("\n7. RESULTADO Y CONDICIONES DE CUMPLIMIENTO (MODELOS):")
        print(
            f"   • Resumen de ramas: {n_cerradas} cerrada(s) (✕) y "
            f"{n_abiertas} abierta(s) (◯)."
        )

        if not satisfacible:
            print(
                "   • CONCLUSIÓN: La base de conocimiento es INSATISFACIBLE (inconsistente).\n"
                "     Todas las ramas se cerraron (✕); no existe ninguna asignación de valores\n"
                "     de verdad en la que todas las reglas se cumplan al mismo tiempo."
            )
        else:
            print(
                "   • CONCLUSIÓN: La base de conocimiento es SATISFACIBLE (consistente).\n"
                "     Todas las reglas se cumplen simultáneamente bajo las siguientes\n"
                "     asignaciones de verdad (ramas abiertas):"
            )
            for idx, (mod_txt, interp_txt) in enumerate(modelos, start=1):
                print(f"     - Rama abierta {idx}: {mod_txt}")
                print(f"       Interpretación: {interp_txt}.")

        self._mostrar_equivalencia_z3()
        print("═" * 74 + "\n")

    def obtener_reporte_texto(self) -> str:
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.ejecutar_y_mostrar()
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
        print("\n8. REPRESENTACIÓN EN CONSTANTES DE Z3 SOLVER:")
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
# 6. INTERFAZ GRÁFICA INTERACTIVA (TKINTER GUI) CON MEMORIA DE ÚLTIMOS 3 NODOS
# =============================================================================

CASOS_PREDEFINIDOS = {
    "Caso 1: Video (Mínimo)": [
        "Si es de día, entonces voy a trabajar",
        "Si llueve, entonces no voy a trabajar",
        "Es de día",
    ],
    "Caso 2: Cinco Conectivos": [
        "Si hay energía y el servidor responde, entonces el sistema opera",
        "El sistema opera si y solo si hay respaldo",
        "No ocurre que (no hay energía o haya falla de red)",
        "El servidor responde",
    ],
    "Caso 3: Insatisfacible": [
        "Si es de día, entonces voy a trabajar",
        "Si llueve, entonces no voy a trabajar",
        "Es de día y llueve",
    ],
    "Caso 4: Examen y Estudio": [
        "Si estudio y hago la práctica, entonces apruebo el examen",
        "Apruebo el examen si y solo si obtengo el título",
        "Estudio y hago la práctica",
    ],
}


def lanzar_interfaz_grafica() -> bool:
    """
    Abre una ventana gráfica interactiva (Tkinter) ideal para usar al presionar
    'Run Python File' (▶) en VS Code, incluyendo memoria de los últimos 3 nodos
    anteriores por cada nodo del árbol y memoria de las últimas 3 ejecuciones.
    """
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

    root.title("Sistemas Expertos y Lógica I - Árboles Semánticos + Memoria de Últimos 3 Nodos")
    root.geometry("1340x860")
    root.minsize(1060, 720)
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
        font=("Segoe UI", 15, "bold"),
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
        text="🌳 Constructor de Árboles Semánticos y Traductor Lógico (Memoria de Últimos 3 Nodos)",
        style="Header.TLabel",
    ).pack(side=tk.LEFT)

    estado_z3_txt = "Z3 Solver: ACTIVO ✓" if Z3_DISPONIBLE else "Z3 Solver: Modo Simbólico"
    lbl_z3 = tk.Label(
        header_frame,
        text=estado_z3_txt,
        bg="#065f46" if Z3_DISPONIBLE else "#475569",
        fg="#ffffff",
        font=("Segoe UI", 9, "bold"),
        padx=10,
        pady=4,
    )
    lbl_z3.pack(side=tk.RIGHT)

    # Contenedor principal dividido
    paned = tk.PanedWindow(
        root, orient=tk.HORIZONTAL, bg=BG_DARK, sashwidth=6, bd=0
    )
    paned.pack(fill=tk.BOTH, expand=True, padx=16, pady=(4, 12))

    panel_izq = ttk.Frame(paned, style="Panel.TFrame", padding=12)
    panel_der = ttk.Frame(paned, style="Panel.TFrame", padding=12)
    paned.add(panel_izq, width=470)
    paned.add(panel_der, width=830)

    # -------------------------------------------------------------------------
    # PANEL IZQUIERDO: ENTRADA DE REGLAS, MEMORIA RECIENTE Y TABLAS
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
        font=("Consolas", 11),
        relief=tk.FLAT,
        padx=8,
        pady=6,
        wrap=tk.WORD,
    )
    txt_entrada.pack(fill=tk.X, pady=(0, 6))

    btn_evaluar = tk.Button(
        panel_izq,
        text="▶  CONSTRUIR ÁRBOL SEMÁNTICO Y GUARDAR EN MEMORIA",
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

    # Botones de Casos Predefinidos
    frame_presets = tk.Frame(panel_izq, bg=BG_PANEL)
    frame_presets.pack(fill=tk.X, pady=(0, 6))

    def cargar_preset(lineas: List[str]):
        txt_entrada.delete("1.0", tk.END)
        txt_entrada.insert(tk.END, "\n".join(lineas))
        ejecutar_analisis()

    for idx_p, (nombre_caso, lineas_caso) in enumerate(CASOS_PREDEFINIDOS.items()):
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
            command=lambda l=lineas_caso: cargar_preset(l),
        )
        b.grid(row=r, column=c, sticky="ew", padx=2, pady=2)
    frame_presets.columnconfigure(0, weight=1)
    frame_presets.columnconfigure(1, weight=1)

    # Sección de Memoria de las Últimas 3 Ejecuciones (con clic para restaurar)
    ttk.Label(
        panel_izq,
        text="🧠 Memoria de las Últimas 3 Evaluaciones (clic para restaurar):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(4, 3))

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
        text="2. Tabla de Átomos Detectados:",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 2))

    tabla_atomos = ttk.Treeview(
        panel_izq, columns=("letra", "significado"), show="headings", height=4
    )
    tabla_atomos.heading("letra", text="Símbolo")
    tabla_atomos.heading("significado", text="Proposición Simple (Significado)")
    tabla_atomos.column("letra", width=70, anchor=tk.CENTER)
    tabla_atomos.column("significado", width=330, anchor=tk.W)
    tabla_atomos.pack(fill=tk.X, pady=(0, 6))

    # Tabla de Memoria de Nodos del Árbol (Cada nodo y sus últimos 3 nodos anteriores)
    ttk.Label(
        panel_izq,
        text="3. Memoria de Nodos (Cada nodo y sus últimos 3 anteriores):",
        style="SubHeader.TLabel",
    ).pack(anchor=tk.W, pady=(2, 2))

    tabla_memoria_nodos = ttk.Treeview(
        panel_izq, columns=("nodo", "anteriores"), show="headings", height=6
    )
    tabla_memoria_nodos.heading("nodo", text="Nodo Actual")
    tabla_memoria_nodos.heading("anteriores", text="Memoria (Últimos 3 Nodos Anteriores)")
    tabla_memoria_nodos.column("nodo", width=125, anchor=tk.W)
    tabla_memoria_nodos.column("anteriores", width=290, anchor=tk.W)
    tabla_memoria_nodos.pack(fill=tk.BOTH, expand=True)

    # -------------------------------------------------------------------------
    # PANEL DERECHO: LIENZO GRÁFICO DEL ÁRBOL SEMÁNTICO + INSPECTOR DE MEMORIA
    # -------------------------------------------------------------------------
    lbl_resultado = tk.Label(
        panel_der,
        text="Resultado del Árbol Semántico",
        bg=BG_CARD,
        fg=FG_TEXT,
        font=("Segoe UI", 10, "bold"),
        padx=12,
        pady=7,
        anchor="w",
        justify=tk.LEFT,
    )
    lbl_resultado.pack(fill=tk.X, pady=(0, 4))

    # Barra Inspectora de Memoria de Nodos (muestra los últimos 3 nodos del árbol o del nodo seleccionado)
    lbl_inspector_memoria = tk.Label(
        panel_der,
        text="🧠 Memoria de Nodos: haz clic en cualquier nodo del árbol para inspeccionar sus últimos 3 nodos anteriores.",
        bg="#1e1b4b",
        fg="#e0e7ff",
        font=("Consolas", 9, "bold"),
        padx=12,
        pady=6,
        anchor="w",
        justify=tk.LEFT,
    )
    lbl_inspector_memoria.pack(fill=tk.X, pady=(0, 6))

    notebook = ttk.Notebook(panel_der)
    notebook.pack(fill=tk.BOTH, expand=True)

    tab_lienzo = ttk.Frame(notebook, style="Panel.TFrame")
    tab_texto = ttk.Frame(notebook, style="Panel.TFrame")
    notebook.add(tab_lienzo, text="  🌳 Árbol Semántico Visual (2D + Memoria por Nodo)  ")
    notebook.add(tab_texto, text="  📄 Reporte Completo + Memoria + Código Z3  ")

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

    # -------------------------------------------------------------------------
    # ACTUALIZAR BOTONES DE MEMORIA DE LAS ÚLTIMAS 3 EVALUACIONES
    # -------------------------------------------------------------------------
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
                if len(etiqueta_btn) > 62:
                    etiqueta_btn = etiqueta_btn[:59] + "..."
                oraciones_guardar = reg.get("oraciones", [])
                btn.configure(
                    text=etiqueta_btn,
                    state=tk.NORMAL,
                    command=lambda ors=oraciones_guardar: cargar_preset(ors),
                )
            else:
                btn.configure(
                    text=f"Memoria #{i + 1}: (vacía)",
                    state=tk.DISABLED,
                )

    # -------------------------------------------------------------------------
    # DIBUJADOR DEL ÁRBOL SEMÁNTICO CON MEMORIA DE LOS ÚLTIMOS 3 NODOS
    # -------------------------------------------------------------------------
    def dibujar_arbol_en_canvas(raiz: NodoArbol):
        canvas_arbol.delete("all")

        dimensiones: Dict[int, Tuple[int, int, int]] = {}
        GAP_H = 42
        GAP_V = 52

        def _medir(n: NodoArbol) -> Tuple[int, int, int]:
            textos = [f"Nodo N{n.id_nodo}"] + [it.texto_mostrar() for it in n.items]
            mem_corta = f"Mem(3): {n.texto_memoria_anteriores()}"
            textos.append(mem_corta)
            if n.es_hoja():
                if n.cerrada:
                    textos.append(f"✕ ({n.motivo_cierre})")
                else:
                    textos.append("◯ (Abierta)")

            max_chars = max((len(t) for t in textos), default=6)
            ancho_caja = max(155, max_chars * 8 + 28)
            alto_caja = len(textos) * 22 + 20

            if n.es_hoja():
                ancho_sub = ancho_caja
            elif len(n.hijos) == 1:
                _, _, sub_h = _medir(n.hijos[0])
                ancho_sub = max(ancho_caja, sub_h)
            else:
                _, _, sub_i = _medir(n.hijos[0])
                _, _, sub_d = _medir(n.hijos[1])
                ancho_sub = max(ancho_caja, sub_i + GAP_H + sub_d)

            dimensiones[id(n)] = (ancho_caja, alto_caja, ancho_sub)
            return ancho_caja, alto_caja, ancho_sub

        _, _, ancho_total_arbol = _medir(raiz)
        margen_x = 50
        margen_y = 35
        ancho_lienzo = max(840, ancho_total_arbol + margen_x * 2)

        alturas_max = [0]

        def mostrar_memoria_nodo(nodo_sel: NodoArbol):
            lbl_inspector_memoria.configure(
                text=(
                    f"🧠 Inspector de {nodo_sel.resumen_corto()}  |  "
                    f"Últimos 3 nodos anteriores en su rama: {nodo_sel.texto_memoria_anteriores()}"
                )
            )

        def _dibujar_subarbol(n: NodoArbol, x_centro: int, y_top: int):
            ancho_caja, alto_caja, _ = dimensiones[id(n)]
            x1 = x_centro - ancho_caja // 2
            x2 = x_centro + ancho_caja // 2
            y2 = y_top + alto_caja
            alturas_max[0] = max(alturas_max[0], y2 + 45)

            if len(n.hijos) == 1:
                h = n.hijos[0]
                y_hijo = y2 + GAP_V
                canvas_arbol.create_line(
                    x_centro, y2, x_centro, y_hijo,
                    fill="#94a3b8", width=2
                )
                _dibujar_subarbol(h, x_centro, y_hijo)
            elif len(n.hijos) == 2:
                h_izq, h_der = n.hijos[0], n.hijos[1]
                _, _, sub_i = dimensiones[id(h_izq)]
                _, _, sub_d = dimensiones[id(h_der)]
                ancho_ambos = sub_i + GAP_H + sub_d
                x_inicio = x_centro - ancho_ambos // 2
                x_izq = x_inicio + sub_i // 2
                x_der = x_inicio + sub_i + GAP_H + sub_d // 2
                y_hijo = y2 + GAP_V
                y_medio = y2 + GAP_V // 2

                canvas_arbol.create_line(
                    x_centro, y2, x_centro, y_medio,
                    fill="#38bdf8", width=2
                )
                canvas_arbol.create_line(
                    x_izq, y_medio, x_der, y_medio,
                    fill="#38bdf8", width=2
                )
                canvas_arbol.create_line(
                    x_izq, y_medio, x_izq, y_hijo,
                    fill="#38bdf8", width=2
                )
                canvas_arbol.create_line(
                    x_der, y_medio, x_der, y_hijo,
                    fill="#38bdf8", width=2
                )
                _dibujar_subarbol(h_izq, x_izq, y_hijo)
                _dibujar_subarbol(h_der, x_der, y_hijo)

            borde_color = "#475569"
            fondo_caja = "#1e293b"
            if n.es_hoja():
                if n.cerrada:
                    borde_color = RED
                    fondo_caja = "#2a1215"
                else:
                    borde_color = GREEN
                    fondo_caja = "#0d2818"

            tag_nodo = f"nodo_{n.id_nodo}"
            canvas_arbol.create_rectangle(
                x1, y_top, x2, y2,
                fill=fondo_caja, outline=borde_color, width=2,
                tags=(tag_nodo,)
            )

            # Encabezado del nodo (ID)
            y_cursor = y_top + 15
            canvas_arbol.create_text(
                x_centro, y_cursor,
                text=f"[Nodo N{n.id_nodo}]",
                fill="#94a3b8",
                font=("Consolas", 9, "bold"),
                tags=(tag_nodo,)
            )
            y_cursor += 20

            # Fórmulas del nodo
            for it in n.items:
                pref = f"{it.etiqueta}: " if it.etiqueta else ""
                texto_f = f"{pref}{it.formula}"
                if it.aplicada:
                    canvas_arbol.create_text(
                        x_centro, y_cursor,
                        text=f"{texto_f}  ✓",
                        fill="#bae6fd",
                        font=("Consolas", 11, "bold"),
                        tags=(tag_nodo,)
                    )
                else:
                    canvas_arbol.create_text(
                        x_centro, y_cursor,
                        text=texto_f,
                        fill="#f8fafc",
                        font=("Consolas", 11, "bold"),
                        tags=(tag_nodo,)
                    )
                y_cursor += 22

            # Línea de Memoria de los últimos 3 nodos anteriores en el propio nodo
            canvas_arbol.create_text(
                x_centro, y_cursor,
                text=f"Mem(3): {n.texto_memoria_anteriores()}",
                fill="#a5b4fc",
                font=("Consolas", 8),
                tags=(tag_nodo,)
            )
            y_cursor += 20

            # Marca de cierre (✕) o rama abierta (◯)
            if n.es_hoja():
                if n.cerrada:
                    canvas_arbol.create_text(
                        x_centro, y_cursor,
                        text=f"✕ ({n.motivo_cierre})",
                        fill="#f87171",
                        font=("Segoe UI", 10, "bold"),
                        tags=(tag_nodo,)
                    )
                else:
                    canvas_arbol.create_text(
                        x_centro, y_cursor,
                        text="◯ (Rama Abierta)",
                        fill="#4ade80",
                        font=("Segoe UI", 10, "bold"),
                        tags=(tag_nodo,)
                    )

            # Permitir clic sobre el nodo para inspeccionar su memoria de 3 nodos anteriores
            canvas_arbol.tag_bind(
                tag_nodo,
                "<Button-1>",
                lambda _e, nodo_actual=n: mostrar_memoria_nodo(nodo_actual),
            )

        _dibujar_subarbol(raiz, ancho_lienzo // 2, margen_y)
        canvas_arbol.configure(scrollregion=(0, 0, ancho_lienzo, alturas_max[0]))

    # -------------------------------------------------------------------------
    # FUNCIÓN DE EJECUCIÓN DEL SISTEMA AL PRESIONAR EL BOTÓN
    # -------------------------------------------------------------------------
    def ejecutar_analisis():
        contenido = txt_entrada.get("1.0", tk.END).strip()
        lineas = [l.strip() for l in contenido.splitlines() if l.strip()]
        if not lineas:
            messagebox.showwarning(
                "Entrada vacía",
                "Por favor escribe al menos una regla o hecho en español.",
            )
            return

        sistema = SistemaReglasSemantico("Evaluación Interactiva en VS Code")
        sistema.cargar_reglas(lineas)
        reporte = sistema.obtener_reporte_texto()

        print(reporte)

        # Actualizar Tabla de Átomos
        for item in tabla_atomos.get_children():
            tabla_atomos.delete(item)
        for atomo in sistema.analizador.orden_atomos:
            tabla_atomos.insert("", tk.END, values=(atomo.letra, atomo.significado))

        # Actualizar Tabla de Memoria de Nodos (cada nodo y sus últimos 3 anteriores)
        assert sistema.constructor is not None
        for item in tabla_memoria_nodos.get_children():
            tabla_memoria_nodos.delete(item)
        for n in sistema.constructor.todos_los_nodos:
            tabla_memoria_nodos.insert(
                "",
                tk.END,
                values=(n.resumen_corto(), n.texto_memoria_anteriores()),
            )

        # Mostrar en el inspector los últimos 3 nodos creados en el árbol
        ult_3 = [n.resumen_corto() for n in sistema.constructor.ultimos_3_nodos_creados]
        lbl_inspector_memoria.configure(
            text=(
                f"🧠 Últimos 3 nodos generados en el árbol: {' ➔ '.join(ult_3)}   "
                f"(Haz clic en cualquier nodo del árbol para ver sus 3 ancestros previos)"
            )
        )

        # Actualizar Banner de Modelos
        satisfacible, n_cerradas, n_abiertas, modelos = sistema.obtener_resumen_modelos()
        if satisfacible:
            lista_mod = "   |   ".join(
                f"Modelo {i}: {m[0]}" for i, m in enumerate(modelos, 1)
            )
            resumen_corto = f"SAT ({ lista_mod })"
            lbl_resultado.configure(
                bg="#065f46",
                fg="#ffffff",
                text=(
                    f"✓ BASE SATISFACIBLE ({n_cerradas} ramas cerradas ✕, "
                    f"{n_abiertas} abierta ◯)  ➔  {lista_mod}"
                ),
            )
        else:
            resumen_corto = "INSATISFACIBLE (Todas ✕)"
            lbl_resultado.configure(
                bg="#7f1d1d",
                fg="#ffffff",
                text=(
                    f"✕ BASE INSATISFACIBLE / INCONSISTENTE: "
                    f"Todas las ramas ({n_cerradas}) se cerraron por contradicción."
                ),
            )

        # Registrar en la Memoria de las Últimas 3 Evaluaciones
        gestor_memoria.registrar_ejecucion(
            oraciones=lineas,
            formulas=[f"{etq}: {form}" for etq, form in sistema.reglas],
            ultimos_3_nodos=ult_3,
            resumen_resultado=resumen_corto,
        )
        actualizar_panel_memoria_reciente()

        # Dibujar el árbol en el Canvas 2D
        dibujar_arbol_en_canvas(sistema.constructor.raiz)

        # Actualizar pestaña de reporte completo
        txt_reporte.delete("1.0", tk.END)
        txt_reporte.insert(tk.END, reporte)

    # Vincular selección en la tabla de memoria de nodos con el inspector superior
    def al_seleccionar_fila_memoria(_event):
        sel = tabla_memoria_nodos.selection()
        if not sel:
            return
        valores = tabla_memoria_nodos.item(sel[0], "values")
        if len(valores) >= 2:
            lbl_inspector_memoria.configure(
                text=f"🧠 Inspector de {valores[0]}  |  Últimos 3 nodos anteriores en su rama: {valores[1]}"
            )

    tabla_memoria_nodos.bind("<<TreeviewSelect>>", al_seleccionar_fila_memoria)
    btn_evaluar.configure(command=ejecutar_analisis)

    # Cargar por defecto el Caso de Prueba Mínimo del Video al abrir la ventana
    cargar_preset(CASOS_PREDEFINIDOS["Caso 1: Video (Mínimo)"])

    root.mainloop()
    return True


# =============================================================================
# 7. CASOS DE PRUEBA DE CONSOLA Y MODO INTERACTIVO EN TERMINAL
# =============================================================================

def ejecutar_caso_minimo_video():
    sistema = SistemaReglasSemantico("Caso de Prueba Mínimo (Ejemplo del Video)")
    sistema.cargar_reglas(CASOS_PREDEFINIDOS["Caso 1: Video (Mínimo)"])
    sistema.ejecutar_y_mostrar()


def ejecutar_caso_cinco_conectivos():
    sistema = SistemaReglasSemantico("Caso de Prueba 2: Conectivos Compuestos (∧, ∨, ¬, →, ↔)")
    sistema.cargar_reglas(CASOS_PREDEFINIDOS["Caso 2: Cinco Conectivos"])
    sistema.ejecutar_y_mostrar()


def ejecutar_caso_insatisfacible():
    sistema = SistemaReglasSemantico("Caso de Prueba 3: Base de Conocimiento Insatisfacible")
    sistema.cargar_reglas(CASOS_PREDEFINIDOS["Caso 3: Insatisfacible"])
    sistema.ejecutar_y_mostrar()


def modo_interactivo():
    """Permite al usuario ingresar sus propias reglas en español desde teclado."""
    print("\n" + "─" * 74)
    print(" MODO INTERACTIVO EN TERMINAL: INGRESA TUS REGLAS EN ESPAÑOL")
    print(" (Escribe una regla o hecho por línea; presiona ENTER en vacío para evaluar)")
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
        sistema = SistemaReglasSemantico("Base de Conocimiento del Usuario")
        sistema.cargar_reglas(reglas_usuario)
        sistema.ejecutar_y_mostrar()


if __name__ == "__main__":
    if "--consola" in sys.argv:
        ejecutar_caso_minimo_video()
        ejecutar_caso_cinco_conectivos()
        ejecutar_caso_insatisfacible()
    elif "--interactivo" in sys.argv:
        modo_interactivo()
    else:
        abrio_gui = lanzar_interfaz_grafica()
        if not abrio_gui:
            ejecutar_caso_minimo_video()
            ejecutar_caso_cinco_conectivos()
            ejecutar_caso_insatisfacible()
            
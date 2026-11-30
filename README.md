Práctica de Sistemas Expertos y Lógica I

Traductor de Lenguaje Natural, Árboles Semánticos, Memoria de Últimos 3 Nodos y Constantes Z3

Este proyecto implementa un sistema en Python con Interfaz Gráfica Interactiva (GUI) y modo consola que traduce reglas y hechos expresados en lenguaje natural (español) a fórmulas de lógica proposicional bien formadas, construye y dibuja visualmente su Árbol Semántico (Tableaux Proposicional) según la metodología de la Prof.ª Yolanda Torres Falcón (UAM), guarda memoria deslizante de los últimos 3 nodos anteriores (deque(maxlen=3)), extrae los modelos de verdad y genera la representación equivalente en constantes de Z3 Solver.

1. Cómo Ejecutar la Interfaz Gráfica en VS Code

Opción A: Con el botón ▶ Run Python File de VS Code (Recomendado)

Abre el archivo sistema_experto_z3.py en Visual Studio Code.

Haz clic en el botón ▶ (Run Python File) en la esquina superior derecha de VS Code (o presiona F5).

Se abrirá automáticamente la ventana de la Interfaz Gráfica, sin necesidad de instalar librerías adicionales (utiliza tkinter, incluido de fábrica en Python para Windows/macOS).

Opción B: Desde la Terminal Integrada de VS Code

Abre la terminal integrada (Ctrl + ~ o Ctrl + ñ) y ejecuta:

Para abrir la ventana de Interfaz Gráfica (GUI):

python sistema_experto_z3.py


Para ingresar reglas por teclado en la terminal:

python sistema_experto_z3.py --interactivo


Para imprimir los casos de prueba en la terminal:

python sistema_experto_z3.py --consola


2. Cómo Funciona la Memoria de los Últimos 3 Nodos

El sistema implementa memoria acotada a tamaño 3 (collections.deque(maxlen=3)) en tres niveles:

Memoria de los últimos 3 nodos anteriores por cada nodo (NodoArbol.memoria_nodos_anteriores):

Cada nodo [N1, N2, N3...] almacena automáticamente una cola deslizante (maxlen=3) con sus últimos 3 nodos antecesores inmediatos en la rama (padre, abuelo y bisabuelo).

Cuando la profundidad supera 3 niveles (por ejemplo N1 -> N2 -> N3 -> N4 -> N6), el nodo N6 conserva únicamente los últimos 3 nodos previos (N2 ➔ N3 ➔ N4).

Puedes hacer clic sobre cualquier nodo en el árbol visual 2D (o en la tabla de memoria de nodos del panel izquierdo) para inspeccionar en la barra superior sus últimos 3 nodos anteriores.

Cola de los últimos 3 nodos generados en el árbol (ultimos_3_nodos_creados):

El constructor mantiene el registro de los últimos 3 nodos expandidos/creados al finalizar el árbol semántico.

Memoria persistente de las últimas 3 evaluaciones (GestorMemoriaReciente):

La interfaz gráfica muestra 3 botones de acceso rápido (Memoria #1, Memoria #2, Memoria #3) y los respalda en memoria_ultimos_3.json para restaurar con un clic cualquiera de los últimos 3 árboles evaluados.

3. Cómo Usar la Interfaz Gráfica (GUI)

Panel Izquierdo (Entrada, Memoria y Tablas)

Cuadro de Reglas y Hechos en Español: escribe o pega tus reglas y hechos (una oración por línea).

Botón ▶ CONSTRUIR ÁRBOL SEMÁNTICO Y GUARDAR EN MEMORIA: analiza el texto, construye el árbol y actualiza la memoria de nodos.

Botones de Casos de Prueba Rápidos: Caso 1: Video (Mínimo), Caso 2: Cinco Conectivos, Caso 3: Insatisfacible y Caso 4: Examen y Estudio.

Memoria de las Últimas 3 Evaluaciones: botones interactivos para recargar cualquiera de las últimas 3 ejecuciones guardadas.

Tabla de Átomos Detectados: muestra cada letra (p, q, r…) y su proposición simple.

Tabla de Memoria de Nodos: lista cada nodo del árbol (N1, N2...) junto a sus últimos 3 nodos anteriores.

Panel Derecho (Visualización del Árbol e Inspector de Memoria)

Banner Superior de Dictamen: indica si la base es SATISFACIBLE (mostrando los modelos p = V, q = V, r = F) o INSATISFACIBLE.

Barra Inspectora de Memoria : muestra la cola de los últimos 3 nodos generados y, al hacer clic sobre cualquier caja del árbol, detalla los últimos 3 nodos anteriores de ese nodo.

Pestaña 1 — Árbol Semántico Visual (2D + Memoria por Nodo): dibuja cada nodo con su identificador [Nodo N#], sus fórmulas con ✓, su línea Mem(3) y su estado ✕ o ◯.

Pestaña 2 —  Reporte Completo + Memoria + Código Z3: incluye el desglose completo en texto y las constantes booleanas de Z3 Solver.
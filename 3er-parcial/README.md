Proyecto 3er Parcial — Sistemas Expertos y Lógica I

Angel Francisco Jaramillo Pizeno  23310317

Motor de Inferencia con Encadenamiento hacia Adelante, Encadenamiento hacia Atrás, Interfaz de Voz, Árboles Semánticos y Z3 Solver

Este proyecto extiende el motor de inferencia y traductor de lenguaje natural del 2do parcial (ubicado en la carpeta 3er-parcial) añadiendo:

Encadenamiento hacia Adelante (Forward Chaining): deduce todo lo posible a partir de los hechos iniciales y muestra el orden cronológico en que se dispara cada regla.

Encadenamiento hacia Atrás (Backward Chaining): evalúa una meta o pregunta en español (ej. ¿voy a trabajar?) y muestra la cadena de reglas y submetas que la justifican.

Interfaz de Voz en Español: permite dictar reglas, hechos o preguntas por micrófono (SpeechRecognition) y escuchar las respuestas en voz alta (pyttsx3).

Árbol Semántico 2D + Memoria de Últimos 3 Nodos + Z3 Solver.

1. Instalación en VS Code

Abre la carpeta 3er-parcial en Visual Studio Code.

Abre la terminal integrada (Ctrl + ~ o Ctrl + ñ).

Instala las dependencias:

pip install -r requirements.txt


Nota sobre micrófono en Windows (Python 3.12–3.14): El sistema usa sounddevice (sin necesidad de compilar PyAudio ni usar Visual C++ Build Tools). Si prefieres instalar todo en un comando:

python -m pip install z3-solver SpeechRecognition pyttsx3 sounddevice


(Si no tienes micrófono en algún momento, el programa sigue funcionando al 100% con entrada por texto y lectura en voz).

2. Cómo Ejecutar el Sistema

Opción A: Interfaz Gráfica (GUI) — Recomendado en VS Code

Abre sistema_experto_z3.py y presiona el botón ▶ (Run Python File) arriba a la derecha (o F5), o ejecuta en terminal:

python sistema_experto_z3.py


Opción B: Consola y Modo Interactivo

Ver todos los casos de prueba en terminal:

python sistema_experto_z3.py --consola


Ingresar reglas y una meta por teclado en terminal:

python sistema_experto_z3.py --interactivo


3. Cómo Usar Cada Extensión en la Interfaz Gráfica

A) Encadenamiento hacia Adelante (Guiado por Datos)

Escribe tus reglas y hechos en el cuadro «1. Reglas y Hechos en Español» (o carga un caso rápido con los botones inferiores).

Haz clic en ▶ EVALUAR BASE (ADELANTE + ATRÁS + ÁRBOL + Z3).

En la pestaña ⚡ Encadenamientos (Adelante y Atrás), el panel superior muestra:

Los hechos iniciales detectados (Hecho inicial [R3: p] ➔ p = V).

El orden exacto en que se dispara cada regla (R1 se dispara porque p es V → q = V («voy a trabajar»)).

El estado final deducido para cada átomo (o alerta si hay contradicción).

B) Encadenamiento hacia Atrás (Guiado por Metas)

En el campo «2. Meta / Pregunta», escribe la meta a demostrar, por ejemplo:

¿voy a trabajar?

¿me gradúo?

¿tiene gripe?

Haz clic en ◀ Probar Meta (o en ▶ EVALUAR BASE...).

El panel inferior muestra si la meta fue ✓ DEMOSTRADA, ✕ REFUTADA o ✕ NO DEMOSTRABLE, junto con el árbol indentado de reglas y submetas que la justifican:

✓ Meta 's' («me gradúo» = V) demostrada por R3 (r → s):
   ✓ Meta 'r' («avanzo de semestre» = V) demostrada por R2 (q → r):
      ✓ Meta 'q' («apruebo lógica» = V) demostrada por R1 (p → q):
         ✓ Meta 'p' («estudio» = V) es un HECHO conocido en R4.


C) Interfaz de Voz (Pulsador Iniciar / Terminar + Lectura en Voz Alta)

🎤 Dictar Regla/Hecho → ⏹ Terminar dictado: funciona como pulsador. Haz clic para comenzar a dictar varias reglas o hechos sin límite de tiempo; haz una pausa breve (~0.7 s) entre cada frase para que cambie de renglón automáticamente y vuelve a hacer clic en ⏹ Terminar dictado al finalizar. Reemplaza el cuadro de reglas y agrega comas antes de entonces.

🎤 Preguntar Meta → ⏹ Terminar pregunta: escucha una pregunta por micrófono (ej. "¿voy a trabajar?"), ejecuta el encadenamiento hacia atrás y responde en voz alta si la meta se demuestra o no.

🔊 Leer Respuesta: lee en voz alta el resumen de las deducciones actuales.

D) Árbol Semántico 2D Interactivo (Zoom y Memoria)

Vista general automática: al evaluar la base, el árbol se ajusta automáticamente al tamaño de la ventana.

Controles: botones 🔍- Alejar, 🔍+ Acercar, 100% y ⛶ Ajustar todo, además de zoom con la rueda del mouse y arrastre con el clic.

Memoria de últimos 3 nodos: haz clic en cualquier nodo del árbol para inspeccionar los últimos 3 nodos anteriores de su rama.

4. Casos de Prueba Incluidos

Caso 1: Ejemplo del Video (Mínimo)

Si es de día, entonces voy a trabajar
Si llueve, entonces no voy a trabajar
Es de día


Meta: ¿voy a trabajar?

Encadenamiento Adelante: R1 se dispara porque p es V → q = V.

Encadenamiento Atrás: ✓ DEMOSTRADA (q por R1, ya que p es hecho en R3).

Caso 2: Cadena de Reglas (Graduación)

Si estudio, entonces apruebo lógica
Si apruebo lógica, entonces avanzo de semestre
Si avanzo de semestre, entonces me gradúo
Estudio y no repruebo


Meta: ¿me gradúo?

Encadenamiento Adelante: dispara en cadena R1 → R2 → R3.

Encadenamiento Atrás: cadena R3 → R2 → R1 → R4.

5. Guion Sugerido para el Video (2–3 minutos)

0:00 – 0:30: Mostrar el repositorio público en GitHub con la carpeta 3er-parcial y el código abierto en VS Code.

0:30 – 1:15: Ejecutar la GUI, cargar el Caso 2 (Cadena Graduación) y mostrar el Encadenamiento hacia Adelante (orden de disparo de reglas R1 → R2 → R3).

1:15 – 2:00: Escribir la meta ¿me gradúo?, presionar ◀ Probar Meta y explicar la cadena de submetas del Encadenamiento hacia Atrás.

2:00 – 2:45: Presionar 🎤 Dictar Regla/Hecho o 🎤 Preguntar Meta, dictar por micrófono y mostrar cómo el sistema transcribe y responde en voz alta (🔊).
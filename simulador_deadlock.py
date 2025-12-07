from collections import defaultdict, deque
import random


class ResourceAllocationGraph:
    """
    Grafo de asignación de recursos:
      - Nodos: procesos (p1, p2...) y recursos (r1, r2...)
      - Aristas:
          P -> R : proceso espera por recurso
          R -> P : recurso asignado a proceso
      - Recursos con *: usan cola en lugar de generar ciclos
    """

    def __init__(self):
        self.adj = defaultdict(set)  # lista de adyacencia
        self.held_by = {}  # recurso -> proceso que lo tiene (o None)
        self.processes = set()
        self.resources = set()
        self.no_deadlock_resources = set()  # recursos marcados con *
        self.resource_queues = defaultdict(deque)  # colas para recursos con *

    # -------- utilidades internas --------
    def _ensure_node(self, node: str):
        _ = self.adj[node]  # fuerza a crear la entrada

    def add_resource(self, resource: str, no_deadlock: bool = False):
        """
        Agrega un recurso. Si no_deadlock=True, el recurso usa cola.
        """
        self.resources.add(resource)
        self._ensure_node(resource)
        if resource not in self.held_by:
            self.held_by[resource] = None
        if no_deadlock:
            self.no_deadlock_resources.add(resource)

    def add_process(self, process: str):
        self.processes.add(process)
        self._ensure_node(process)

    def _add_edge(self, u: str, v: str):
        self._ensure_node(u)
        self._ensure_node(v)
        self.adj[u].add(v)

    def _remove_edge(self, u: str, v: str):
        if v in self.adj.get(u, set()):
            self.adj[u].remove(v)

    # -------- lógica de asignación / solicitud --------
    def request_resource(self, process: str, resource: str):
        """
        Maneja un 'process,resource' en el archivo:
        - Si el recurso tiene *, usa cola (no genera ciclos)
        - Si el recurso está libre -> se asigna R -> P
        - Si está ocupado -> el proceso queda en espera P -> R
        """
        self.add_process(process)

        holder = self.held_by.get(resource)

        # Si es un recurso con * (no genera deadlock)
        if resource in self.no_deadlock_resources:
            if holder is None:
                # asignar directamente
                self._add_edge(resource, process)
                self.held_by[resource] = process
                print(f"  [GRAFO] {resource} -> {process} (asignado, recurso sin bloqueo)")
            else:
                # agregar a la cola, NO crear arista P -> R
                self.resource_queues[resource].append(process)
                print(f"  [GRAFO] {process} -> Cola de {resource} (esperando; lo tiene {holder})")
        else:
            # Recurso normal (puede generar deadlock)
            if holder is None:
                # asignar directamente
                self._add_edge(resource, process)
                self.held_by[resource] = process
                print(f"  [GRAFO] {resource} -> {process} (asignado)")
            else:
                # el recurso está ocupado: proceso queda esperando
                self._add_edge(process, resource)
                print(f"  [GRAFO] {process} -> {resource} (esperando; lo tiene {holder})")

    def _grant_resource_if_possible(self, resource: str):
        """
        Si el recurso está libre:
        - Para recursos con *: asigna al primero en la cola
        - Para recursos normales: asigna al primero que tenga P -> R
        """
        if self.held_by.get(resource) is not None:
            return

        # Si es un recurso con * (usa cola)
        if resource in self.no_deadlock_resources:
            if self.resource_queues[resource]:
                next_process = self.resource_queues[resource].popleft()
                print(f"  [GRAFO] {resource} se asigna a {next_process} (desde cola)")
                self._add_edge(resource, next_process)
                self.held_by[resource] = next_process
            return

        # Recurso normal: buscar procesos que tengan arista P -> R
        for node, neighbors in self.adj.items():
            if node in self.processes and resource in neighbors:
                # este proceso estaba esperando; se le asigna
                print(f"  [GRAFO] {resource} se reasigna a {node} (liberado y otorgado)")
                self._remove_edge(node, resource)  # quitar P -> R
                self._add_edge(resource, node)  # poner R -> P
                self.held_by[resource] = node
                break

    def terminate_process(self, process: str):
        """
        Termina un proceso:
          - Libera todos los recursos que tiene (R -> P)
          - Quita todas sus solicitudes (P -> R)
          - Quita referencias al proceso en el grafo
          - Remueve de las colas si está esperando
        """
        if process not in self.processes:
            return

        print(f"  [GRAFO] Terminando {process}: liberando recursos y eliminando aristas")

        # Remover de las colas de recursos con *
        for resource in self.no_deadlock_resources:
            if process in self.resource_queues[resource]:
                self.resource_queues[resource].remove(process)
                print(f"  [GRAFO] {process} removido de la cola de {resource}")

        # liberar recursos asignados a este proceso
        for r, holder in list(self.held_by.items()):
            if holder == process:
                self._remove_edge(r, process)
                self.held_by[r] = None
                self._grant_resource_if_possible(r)

        # eliminar todas las aristas P -> R del proceso
        if process in self.adj:
            self.adj.pop(process, None)

        # eliminar aristas entrantes al proceso (R -> P o P' -> P si existiera)
        for node in list(self.adj.keys()):
            if process in self.adj[node]:
                self.adj[node].remove(process)

        self.processes.discard(process)

    # -------- detección de ciclos (deadlock) --------
    def has_cycle(self) -> bool:
        """
        DFS para detectar ciclos en el grafo dirigido.
        Si hay un ciclo, consideramos que hay deadlock.
        """
        visited = set()
        stack = set()

        def dfs(u: str) -> bool:
            visited.add(u)
            stack.add(u)
            for v in self.adj[u]:
                if v not in visited:
                    if dfs(v):
                        return True
                elif v in stack:
                    return True
            stack.remove(u)
            return False

        for node in list(self.adj.keys()):
            if node not in visited:
                if dfs(node):
                    return True
        return False


class DeadlockSimulator:
    """
    Simulador de asignación de recursos con control de recursos sin bloqueo (*).
    """

    def __init__(self):
        self.rag = ResourceAllocationGraph()

        # Métricas por proceso
        self.arrival_time = {}
        self.finish_time = {}
        self.total_blocked = defaultdict(int)
        self.blocked_since = {}

        self.deadlock_detected = False
        self.deadlock_time = None

    # -------- gestión de bloqueo --------
    def _is_blocked(self, process: str) -> bool:
        """
        Un proceso está bloqueado si:
        - Tiene alguna arista P -> R (espera recurso normal)
        - Está en alguna cola de recurso con *
        """
        neighbors = self.rag.adj.get(process, set())
        for v in neighbors:
            if v in self.rag.resources:
                return True

        # Verificar si está en alguna cola
        for queue in self.rag.resource_queues.values():
            if process in queue:
                return True

        return False

    def _update_block_states(self, current_time: int):
        """
        Actualiza los tiempos de bloqueo de todos los procesos.
        """
        for p in self.rag.processes | set(self.arrival_time.keys()):
            blocked = self._is_blocked(p)

            if blocked and p not in self.blocked_since:
                self.blocked_since[p] = current_time
            elif (not blocked) and (p in self.blocked_since):
                self.total_blocked[p] += current_time - self.blocked_since[p]
                del self.blocked_since[p]

    # -------- simulación principal --------
    def simulate_events(self, events):
        """
        Simula eventos ordenados por tiempo.
        """
        if not events:
            print("No hay eventos para simular.")
            return

        events = sorted(events, key=lambda e: e["time"])
        first_time = events[0]["time"]
        last_time = events[-1]["time"]

        print("\n=== INICIO DE LA SIMULACIÓN ===\n")
        for ev in events:
            t = ev["time"]
            etype = ev["type"]

            if etype == "request":
                p = ev["process"]
                r = ev["resource"]
                print(f"[t={t}] {p} solicita {r}")

                if p not in self.arrival_time:
                    self.arrival_time[p] = t

                self.rag.request_resource(p, r)
                self._update_block_states(t)

                # detección de deadlock
                if self.rag.has_cycle():
                    print("❌ DEADLOCK DETECTADO ❌")
                    self.deadlock_detected = True
                    self.deadlock_time = t
                    break

            elif etype == "finish":
                p = ev["process"]
                print(f"[t={t}] {p} finaliza")

                if p in self.blocked_since:
                    self.total_blocked[p] += t - self.blocked_since[p]
                    del self.blocked_since[p]

                self.rag.terminate_process(p)
                self.finish_time[p] = t
                self._update_block_states(t)

        # cerrar bloqueos de procesos que quedaron bloqueados al final
        final_time = self.deadlock_time if self.deadlock_detected else last_time
        for p in list(self.blocked_since.keys()):
            self.total_blocked[p] += final_time - self.blocked_since[p]
        self.blocked_since.clear()

        print("\n=== FIN DE LA SIMULACIÓN ===")
        self._print_metrics(first_time, final_time)

    # -------- métricas --------
    def _print_metrics(self, first_time: int, final_time: int):
        completed = len(self.finish_time)
        sim_duration = max(1, final_time - first_time)

        if self.total_blocked:
            avg_wait = sum(self.total_blocked.values()) / len(self.total_blocked)
        else:
            avg_wait = 0.0

        throughput = completed / sim_duration

        print(f"\n--- MÉTRICAS ---")
        print(f"Procesos completados       : {completed}")
        print(f"Duración de la simulación  : {sim_duration} unidades de tiempo")
        print(f"Throughput                 : {throughput:.3f} procesos/unidad tiempo")
        print(f"Tiempo promedio de espera  : {avg_wait:.2f} unidades de tiempo")

        print("\nDetalle por proceso:")
        for p in sorted(set(self.arrival_time.keys()) | set(self.finish_time.keys())):
            arr = self.arrival_time.get(p, None)
            fin = self.finish_time.get(p, None)
            wait = self.total_blocked.get(p, 0)
            print(f"  {p}: llegada={arr}, fin={fin}, espera_total={wait}")


# =====================================================
# LECTURA DEL ARCHIVO DE CONFIGURACIÓN
# =====================================================

def load_events_from_config(path: str):
    """
    Lee el archivo con formato:
      *r1,r2,r3  (recursos con * no generan deadlock)
      0,p1,r1
      ...
    """
    resources = []
    events = []

    with open(path, "r", encoding="utf-8") as f:
        lines = [line.strip() for line in f.readlines() if line.strip()]

    # primera línea: recursos
    resource_list = [x.strip() for x in lines[0].split(",")]

    for r in resource_list:
        if r.startswith("*"):
            resources.append((r[1:], True))  # (nombre, no_deadlock)
        else:
            resources.append((r, False))

    # resto: eventos
    for line in lines[1:]:
        parts = [x.strip() for x in line.split(",")]

        if len(parts) == 3:
            t_str, p, r = parts
            t = int(t_str)
            events.append({
                "time": t,
                "type": "request",
                "process": p,
                "resource": r,
            })
        elif len(parts) == 2:
            t_str, p = parts
            t = int(t_str)
            events.append({
                "time": t,
                "type": "finish",
                "process": p,
            })
        else:
            raise ValueError(f"Línea inválida en config: {line}")

    return resources, events


# =====================================================
# ESCENARIO ALEATORIO
# =====================================================

def build_random_scenario():
    """
    Genera un escenario donde P1..P5 compiten por R1 y R2.
    """
    processes = [f"p{i}" for i in range(1, 6)]
    resources = [("r1", False), ("r2", False)]
    events = []

    t = 0

    for p in processes:
        r = random.choice(["r1", "r2"])
        events.append({"time": t, "type": "request", "process": p, "resource": r})
        t += 1

    for _ in range(10):
        p = random.choice(processes)
        r = random.choice(["r1", "r2"])
        events.append({"time": t, "type": "request", "process": p, "resource": r})
        t += 1

    random.shuffle(processes)
    for p in processes:
        events.append({"time": t, "type": "finish", "process": p})
        t += 1

    return resources, events


# =====================================================
#                    MAIN / MENÚ
# =====================================================

def main():
    while True:
        print("\n===== SIMULADOR DE DEADLOCK (TAREA 4) =====")
        print("1) Cargar archivo de configuración y simular")
        print("2) Escenario aleatorio P1..P5 con R1,R2")
        print("3) Salir")

        opcion = input("Elija una opción: ").strip()

        if opcion == "1":
            path = input("Ruta del archivo de configuración: ").strip()
            try:
                resources, events = load_events_from_config(path)
            except Exception as e:
                print(f"Error leyendo archivo: {e}")
                input("\nPresione Enter para volver al menú...")
                continue

            sim = DeadlockSimulator()
            for r_name, no_deadlock in resources:
                sim.rag.add_resource(r_name, no_deadlock)
                if no_deadlock:
                    print(f"Recurso {r_name} marcado como sin bloqueo (*)")

            sim.simulate_events(events)
            input("\nPresione Enter para volver al menú...")

        elif opcion == "2":
            resources, events = build_random_scenario()
            print("\nRecursos del escenario aleatorio: r1, r2")
            sim = DeadlockSimulator()
            for r_name, no_deadlock in resources:
                sim.rag.add_resource(r_name, no_deadlock)
            sim.simulate_events(events)
            input("\nPresione Enter para volver al menú...")

        elif opcion == "3":
            print("Saliendo...")
            break
        else:
            print("Opción inválida.")
            input("\nPresione Enter para volver al menú...")


if __name__ == "__main__":
    main()
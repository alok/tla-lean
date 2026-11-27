/-
  Tla/Engine/Tarjan.lean
  Iterative (stack-safe) Tarjan Strongly Connected Components + generalized Büchi /
  fairness accepting-cycle search + shortest lasso counterexample extraction.
  Matches `Tla.Proofs.LivenessSoundness.Lasso` and `docs/STATECHART_JSON_SPEC.md`.

  Pure Lean 4, computable, zero `sorry`, `autoImplicit = false`.
-/

namespace Tla.Engine

/-- Result of finding an accepting lasso counterexample in a directed behavior graph.
    - `stem`: node indices `[n_0, ..., n_{k-1}]` before the cycle starts (`n_0 ∈ inits`).
    - `cycle`: non-empty node indices `[c_0, ..., c_{m-1}]` where edges exist
      `n_{k-1} -> c_0` (if stem non-empty), `c_i -> c_{i+1}`, and `c_{m-1} -> c_0`.
    - `loopStart`: 0-based index of `c_0` inside `stem ++ cycle` (equals `stem.size`).
    - `stutters`: `true` iff `cycle.size == 1` (single-node stuttering / self-loop cycle). -/
structure GraphLasso where
  stem      : Array Nat
  cycle     : Array Nat
  loopStart : Nat
  stutters  : Bool
  deriving Repr, BEq, Inhabited

/-- Iterative Tarjan SCC algorithm on a directed graph with `n` vertices `0..n-1`
    and an optional vertex mask `allowed` (`allowed[u] == true` iff vertex `u` is included).
    Stack-safe for arbitrarily large graphs (uses explicit work stack instead of recursion).
    Returns SCCs as arrays of vertex IDs. -/
def tarjanScc (n : Nat) (adj : Array (Array Nat))
    (allowed : Option (Array Bool) := none) : Array (Array Nat) := Id.run do
  let isAllowed (u : Nat) : Bool :=
    match allowed with
    | none => u < n
    | some mask => u < n && mask.getD u false
  let mut disc : Array Nat := Array.replicate n 0     -- 0 = unvisited, else 1-based discovery time
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut tarjanStack : Array Nat := #[]
  let mut timer : Nat := 0
  let mut sccs : Array (Array Nat) := #[]
  -- Explicit DFS call stack: entries `(node, nextEdgeIdx)`
  let mut callStack : Array (Nat × Nat) := #[]
  for start in [:n] do
    if !isAllowed start || disc[start]! != 0 then
      continue
    timer := timer + 1
    disc := disc.set! start timer
    low := low.set! start timer
    onStack := onStack.set! start true
    tarjanStack := tarjanStack.push start
    callStack := callStack.push (start, 0)
    while !callStack.isEmpty do
      let (u, ei) := callStack.back!
      let nbrs := adj.getD u #[]
      if ei < nbrs.size then
        callStack := callStack.set! (callStack.size - 1) (u, ei + 1)
        let v := nbrs[ei]!
        if !isAllowed v then
          continue
        if disc[v]! == 0 then
          timer := timer + 1
          disc := disc.set! v timer
          low := low.set! v timer
          onStack := onStack.set! v true
          tarjanStack := tarjanStack.push v
          callStack := callStack.push (v, 0)
        else if onStack[v]! then
          let lv := disc[v]!
          if lv < low[u]! then
            low := low.set! u lv
      else
        callStack := callStack.pop
        if !callStack.isEmpty then
          let (p, _) := callStack.back!
          if low[u]! < low[p]! then
            low := low.set! p low[u]!
        if low[u]! == disc[u]! then
          let mut comp : Array Nat := #[]
          while !tarjanStack.isEmpty do
            let w := tarjanStack.back!
            tarjanStack := tarjanStack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            if w == u then break
          sccs := sccs.push comp
  return sccs

/-- Check whether an SCC contains at least one cycle (size ≥ 2, or self-loop edge `u -> u`). -/
def isNonTrivialScc (adj : Array (Array Nat)) (comp : Array Nat) : Bool :=
  if comp.size ≥ 2 then
    true
  else if comp.size == 1 then
    let u := comp[0]!
    (adj.getD u #[]).contains u
  else
    false

/-- Compute BFS reachability, distances, and parent pointers from `inits` in `adj`.
    Returns `(dist, parent)` where `dist[u] == 0` iff unreachable, else `1 + hopDistance`,
    and `parent[u] == -1` for initial nodes or unreachable nodes. -/
def bfsShortestPaths (n : Nat) (adj : Array (Array Nat)) (inits : Array Nat) :
    Array Nat × Array Int := Id.run do
  let mut dist : Array Nat := Array.replicate n 0
  let mut parent : Array Int := Array.replicate n (-1)
  let mut queue : Array Nat := Array.mkEmpty (min n 1024)
  for u in inits do
    if u < n && dist[u]! == 0 then
      dist := dist.set! u 1
      queue := queue.push u
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    let dNext := dist[u]! + 1
    for v in adj.getD u #[] do
      if v < n && dist[v]! == 0 then
        dist := dist.set! v dNext
        parent := parent.set! v (Int.ofNat u)
        queue := queue.push v
  return (dist, parent)

/-- Reconstruct node path `[init, ..., target]` from BFS `parent` array. -/
def reconstructNodePath (parent : Array Int) (target : Nat) : Array Nat := Id.run do
  let mut rev : Array Nat := #[]
  let mut cur : Int := Int.ofNat target
  let mut fuel := parent.size + 1
  while cur >= 0 && fuel > 0 do
    fuel := fuel - 1
    let idx := cur.toNat
    rev := rev.push idx
    cur := parent.getD idx (-1)
  return rev.reverse

/-- Find a shortest non-empty path inside `inComp` from `src` to any node satisfying `isGoal`.
    If `requireStep == true`, paths of length 0 (`src` itself) are excluded so `src -> ... -> src`
    finds a genuine cycle! Returns the path EXCLUDING `src` and INCLUDING the goal node. -/
def shortestPathInComp (n : Nat) (adj : Array (Array Nat)) (inComp : Array Bool)
    (src : Nat) (isGoal : Nat → Bool) (requireStep : Bool) : Option (Array Nat) := Id.run do
  if !requireStep && isGoal src then
    return some #[]
  let mut visited : Array Bool := Array.replicate n false
  let mut parent : Array Int := Array.replicate n (-1)
  let mut queue : Array Nat := #[]
  if !requireStep then
    visited := visited.set! src true
  for v in adj.getD src #[] do
    if v < n && inComp.getD v false && !visited[v]! then
      visited := visited.set! v true
      parent := parent.set! v (Int.ofNat src)
      if isGoal v then
        return some #[v]
      queue := queue.push v
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for v in adj.getD u #[] do
      if v < n && inComp.getD v false && !visited[v]! then
        visited := visited.set! v true
        parent := parent.set! v (Int.ofNat u)
        if isGoal v then
          -- Reconstruct path from src (exclusive) to v (inclusive)
          let mut rev : Array Nat := #[v]
          let mut cur : Int := Int.ofNat u
          let mut fuel := n + 1
          while cur >= 0 && cur.toNat != src && fuel > 0 do
            fuel := fuel - 1
            rev := rev.push cur.toNat
            cur := parent.getD cur.toNat (-1)
          return some rev.reverse
        queue := queue.push v
  return none

/-- Find a shortest path inside `inComp` from `src` to an edge `(u, v)` satisfying `isGoalEdge u v`.
    Returns `(pathAfterSrcUpToV)` so the last edge of the returned sequence satisfies `isGoalEdge`. -/
def shortestPathToEdgeInComp (n : Nat) (adj : Array (Array Nat)) (inComp : Array Bool)
    (src : Nat) (isGoalEdge : Nat → Nat → Bool) : Option (Array Nat) := Id.run do
  -- First check outgoing edges directly from `src`
  for v in adj.getD src #[] do
    if v < n && inComp.getD v false && isGoalEdge src v then
      return some #[v]
  let mut visited : Array Bool := Array.replicate n false
  let mut parent : Array Int := Array.replicate n (-1)
  let mut queue : Array Nat := #[src]
  visited := visited.set! src true
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    for v in adj.getD u #[] do
      if v < n && inComp.getD v false then
        if isGoalEdge u v then
          -- Reconstruct path src -> ... -> u -> v (excluding src)
          let mut rev : Array Nat := #[v]
          let mut cur : Nat := u
          let mut fuel := n + 1
          while cur != src && fuel > 0 do
            fuel := fuel - 1
            rev := rev.push cur
            let p := parent.getD cur (-1)
            if p < 0 then break
            cur := p.toNat
          return some rev.reverse
        if !visited[v]! then
          visited := visited.set! v true
          parent := parent.set! v (Int.ofNat u)
          queue := queue.push v
  return none

/-- Generalized Büchi / fairness accepting-cycle specification over a behavior graph:
    - `allowedNodes`: optional restriction mask (`<>[]G` / `[]¬P` cycle-stay condition).
    - `reqStateSets`: list of infinitely-often state predicates `[]<>S_k` that must each
      hit ≥1 node in the cycle.
    - `reqEdgePreds`: list of infinitely-often action predicates `[]<>A_m` that must each
      hit ≥1 edge `(u, v)` inside the cycle. -/
structure AcceptanceSpec where
  allowedNodes : Option (Array Bool) := none
  reqStateSets : Array (Array Bool) := #[]
  reqEdgePreds : Array (Nat → Nat → Bool) := #[]

/-- Find a shortest accepting lasso counterexample in `(n, adj, inits)` satisfying `acc`,
    using iterative Tarjan SCC + BFS shortest prefix + shortest witness-visiting cycle! -/
def findAcceptingLasso (n : Nat) (adj : Array (Array Nat)) (inits : Array Nat)
    (acc : AcceptanceSpec) : Option GraphLasso := Id.run do
  if n == 0 || inits.isEmpty then return none
  let (dist, parent) := bfsShortestPaths n adj inits
  -- Build combined reachability + allowed mask
  let mut mask : Array Bool := Array.replicate n false
  for u in [:n] do
    let reach : Bool := dist[u]! != 0
    let ok : Bool := match acc.allowedNodes with
      | none => reach
      | some a => reach && a.getD u false
    if ok then mask := mask.set! u true
  let sccs := tarjanScc n adj (some mask)
  let mut bestLasso : Option GraphLasso := none
  let mut bestLen : Nat := 0
  for comp in sccs do
    if !isNonTrivialScc adj comp then
      continue
    -- Mark membership in this SCC
    let mut inComp : Array Bool := Array.replicate n false
    for u in comp do inComp := inComp.set! u true
    -- Check all infinitely-often state acceptance sets
    let mut stateOk := true
    for reqSet in acc.reqStateSets do
      let mut found := false
      for u in comp do
        if reqSet.getD u false then
          found := true
          break
      if !found then
        stateOk := false
        break
    if !stateOk then continue
    -- Check all infinitely-often edge acceptance predicates
    let mut edgeOk := true
    for edgePred in acc.reqEdgePreds do
      let mut found := false
      for u in comp do
        for v in adj.getD u #[] do
          if inComp.getD v false && edgePred u v then
            found := true
            break
        if found then break
      if !found then
        edgeOk := false
        break
    if !edgeOk then continue
    -- Pick entry vertex `c0 ∈ comp` with minimum distance from `inits`
    let mut c0 := comp[0]!
    let mut bestD := dist[c0]!
    for u in comp do
      let d := dist[u]!
      if d < bestD then
        c0 := u
        bestD := d
    -- Build cycle starting at `c0`, visiting every required state set and required edge
    let mut cycle : Array Nat := #[c0]
    let mut cur := c0
    let mut valid := true
    for reqSet in acc.reqStateSets do
      if !cycle.any (fun u => reqSet.getD u false) then
        match shortestPathInComp n adj inComp cur (fun u => reqSet.getD u false) false with
        | some seg =>
          for x in seg do cycle := cycle.push x
          if !seg.isEmpty then cur := seg.back!
        | none =>
          valid := false
          break
    if !valid then continue
    for edgePred in acc.reqEdgePreds do
      let mut alreadyHit := false
      for i in [:cycle.size - 1] do
        if edgePred cycle[i]! cycle[i + 1]! then
          alreadyHit := true
          break
      if !alreadyHit then
        match shortestPathToEdgeInComp n adj inComp cur edgePred with
        | some seg =>
          for x in seg do cycle := cycle.push x
          if !seg.isEmpty then cur := seg.back!
        | none =>
          valid := false
          break
    if !valid then continue
    -- Close the cycle back to `c0`
    let hasBackEdge := (adj.getD cur #[]).contains c0
    if !hasBackEdge then
      match shortestPathInComp n adj inComp cur (fun u => u == c0) true with
      | some seg =>
        -- `seg` ends with `c0`; append all nodes EXCEPT the trailing `c0`
        if seg.size > 0 then
          for i in [:seg.size - 1] do
            cycle := cycle.push seg[i]!
      | none =>
        continue
    -- Build stem `[init, ..., prev]` excluding `c0`
    let fullStem := reconstructNodePath parent c0
    let stem := if fullStem.size > 0 then fullStem.extract 0 (fullStem.size - 1) else #[]
    let totalLen := stem.size + cycle.size
    let lasso : GraphLasso := {
      stem      := stem
      cycle     := cycle
      loopStart := stem.size
      stutters  := cycle.size == 1
    }
    if bestLasso.isNone || totalLen < bestLen then
      bestLasso := some lasso
      bestLen := totalLen
  return bestLasso

end Tla.Engine

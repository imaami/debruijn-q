module

public import DeBruijn.Tour
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DeBruijn.Best

variable {V E : Type*}

/-- The orders in which a circuit leaves a vertex. -/
def exits [DecidableEq V] (G : ArcGraph V E) (l : List E) (v : V) := l.filter fun e => G.src e = v

/-- The final item in each nonroot queue supplies its tree edge. -/
def lastExit [DecidableEq V] (r : V) (rows : V → List E) (v : V) :=
  if v = r then none else (rows v).getLast?

/-- Local orders with each nonroot tree edge placed last and the prescribed root edge first. -/
structure IsOrder [DecidableEq V] (G : ArcGraph V E) (first : E) (rows : V → List E) : Prop where
  nodup : ∀ v, (rows v).Nodup
  mem : ∀ v e, e ∈ rows v ↔ G.src e = v
  head : (rows (G.src first)).head? = some first
  reaches : ∀ v, G.Reaches (lastExit (G.src first) rows) (G.src first) v

/-- The spanning tree encoded by the last exits of the nonroot queues. -/
def IsOrder.tree [DecidableEq V] {G : ArcGraph V E} {first rows} (h : IsOrder G first rows) :
    G.InTree (G.src first) where
  parent := lastExit (G.src first) rows
  atRoot := by simp [lastExit]
  source := by
    intro v e he
    by_cases hv : v = G.src first
    · simp [lastExit,hv] at he
    · exact ((h.mem v e).mp (List.mem_of_getLast? (by simpa [lastExit,hv] using he)))
  reaches := h.reaches

private inductive Walk (G : ArcGraph V E) (root : V) : V → List E → Prop where
  | nil : Walk G root root []
  | cons {e tail} : Walk G root (G.dst e) tail → Walk G root (G.src e) (e :: tail)

private theorem last_of_cons {a : E} {l : List E} {e : E} (h : l.getLast? = some e) :
    (a::l).getLast? = some e := by cases l <;> simp_all

private theorem tail_last [DecidableEq V] {G : ArcGraph V E} {e : E} {tail : List E} {v : V} {f : E}
    (h : (exits G tail v).getLast? = some f) : (exits G (e::tail) v).getLast? = some f := by
  by_cases he : G.src e = v
  · simpa [exits, he] using last_of_cons (a := e) h
  · simpa [exits, he] using h

private theorem walk_reaches [DecidableEq V] {G : ArcGraph V E} {r u : V} {l : List E} (h : Walk G r u l)
    (p : V → Option E)
    (hp : ∀ v e, v ≠ r → (exits G l v).getLast? = some e → p v = some e) :
    G.Reaches p r u ∧ ∀ f ∈ l, G.Reaches p r (G.src f) := by
  induction h with
  | nil => exact ⟨.root, by simp⟩
  | @cons e tail ht ih =>
    obtain ⟨hd,hl⟩ := ih (fun v f hv hf => hp v f hv (tail_last hf))
    have hsrc : G.Reaches p r (G.src e) := by
      by_cases hroot : G.src e = r
      · rw [hroot]; exact .root
      by_cases hrest : ∃ f ∈ tail, G.src f = G.src e
      · obtain ⟨f, hf, he⟩ := hrest
        exact he ▸ hl f hf
      · apply ArcGraph.ReachesVia.step (e := e) _ hd
        apply hp _ _ hroot
        have hnil : exits G tail (G.src e) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro f hf
          obtain ⟨hf,eq⟩ := List.mem_filter.mp hf
          exact hrest ⟨f, hf, by simpa using eq⟩
        simp [exits, show tail.filter (fun f => decide (G.src f = G.src e)) = [] from hnil]
    refine ⟨hsrc, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hm
    · exact hsrc
    · exact hl _ hm

private theorem walk_of_chain {G : ArcGraph V E} {r : V} (e : E) (l : List E)
    (hc : (e::l).IsChain (fun a b => G.dst a = G.src b))
    (he : ∀ f, (e::l).getLast? = some f → G.dst f = r) : Walk G r (G.src e) (e::l) := by
  induction l generalizing e with
  | nil =>
    have h := he e (by simp)
    apply Walk.cons
    rw [h]; exact .nil
  | cons f l ih =>
    obtain ⟨hl,ht⟩ := List.isChain_cons_cons.mp hc
    apply Walk.cons
    rw [hl]; exact ih f ht (fun x hx => he x (last_of_cons hx))

private theorem Walk.head {G : ArcGraph V E} {r u} {l : List E} (w : Walk G r u l) :
    ∀ f, l.head? = some f → G.src f = u := by cases w <;> simp

private theorem Walk.empty {G : ArcGraph V E} {r u} (w : Walk G r u []) : u = r := by
  cases w; rfl

private theorem Walk.chain {G : ArcGraph V E} {r u} {l : List E} (w : Walk G r u l) :
    l.IsChain (fun a b => G.dst a = G.src b) := by
  induction w with
  | nil => simp
  | @cons e tail ht ih =>
    cases tail with
    | nil => simp
    | cons f l => exact List.isChain_cons_cons.mpr ⟨(ht.head f (by simp)).symm, ih⟩

private theorem Walk.last {G : ArcGraph V E} {r u} {l : List E} (w : Walk G r u l) :
    ∀ f, l.getLast? = some f → G.dst f = r := by
  induction w with
  | nil => simp
  | @cons e tail ht ih =>
    cases tail with
    | nil => simpa using ht.empty
    | cons f l => simpa using ih

private theorem order_of_tour [DecidableEq V] {G : ArcGraph V E} {first : E} {l : List E}
    (h : IsTour G first l) (pos : ∀ v, ∃ e, G.src e = v) : IsOrder G first (exits G l) := by
  have hl := h.head
  cases l with
  | nil => simp at hl
  | cons e tail =>
    have ef : e = first := by simpa using hl
    subst e
    have w := walk_of_chain first tail h.chain h.close
    refine ⟨fun v => h.nodup.filter _, fun v e => ?_, by simp [exits], ?_⟩
    · simp [exits, h.all e]
    · intro v
      obtain ⟨f,rfl⟩ := pos v
      exact (walk_reaches w _ (fun u g hu hg => by simpa [lastExit,hu] using hg)).2 f (h.all f)



/-- Consume the queue at the current vertex and move to the destination. -/
def follow [DecidableEq V] (G : ArcGraph V E) : ℕ → V → (V → List E) → List E
  | 0, _, _ => []
  | n+1, u, rows => match rows u with
    | [] => []
    | e::tail => e :: follow G n (G.dst e) (Function.update rows u tail)

/-- Queue probes and assignments performed while emitting a tour. -/
structure TableWalk (E : Type*) where
  tour : List E
  reads : ℕ
  writes : ℕ

/-- Indexed execution of the local orders. Each nonempty iteration consumes one
edge, looks up one outgoing queue and replaces that queue by its tail. -/
def followTable {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) :
    ℕ → V → Vector (List E) N → TableWalk E
  | 0, _, _ => ⟨[],0,0⟩
  | n+1, u, table => match table[(vc u).val] with
    | [] => ⟨[],1,0⟩
    | e::tail =>
      let rest := followTable G vc n (G.dst e) (table.set (vc u).val tail)
      ⟨e :: rest.tour, rest.reads + 1, rest.writes + 1⟩

/-- Tail-recursive worker for `followTable`. The reversed tour is materialized
once when the walk stops. Each step passes the updated vector to the next
iteration and releases the preceding vector. -/
def followTableAux {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) :
    ℕ → V → Vector (List E) N → List E → ℕ → TableWalk E
  | 0, _, _, rev, used => ⟨rev.reverse, used, used⟩
  | n+1, u, table, rev, used => match table[(vc u).val] with
    | [] => ⟨rev.reverse, used+1, used⟩
    | e :: tail => followTableAux G vc n (G.dst e) (table.set (vc u).val tail) (e :: rev) (used+1)

private theorem followTableAux_eq {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N)
    (n : ℕ) (u : V) (table : Vector (List E) N) (rev : List E) (used : ℕ) :
    followTableAux G vc n u table rev used =
      let rest := followTable G vc n u table
      ⟨rev.reverse ++ rest.tour, used + rest.reads, used + rest.writes⟩ := by
  induction n generalizing u table rev used with
  | zero => simp [followTable, followTableAux]
  | succ n ih =>
    cases h : table[(vc u).val] with
    | nil => simp [followTable, followTableAux, h]
    | cons e tail =>
      simp [followTable, followTableAux, h, ih, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1]

/-- The compiled implementation of the indexed walk. -/
def followTableTR {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) (n : ℕ) (u : V)
    (table : Vector (List E) N) : TableWalk E :=
  followTableAux G vc n u table [] 0

@[csimp] theorem followTable_eq_TR : @followTable = @followTableTR := by
  funext V E N G vc n u table
  simp [followTableTR, followTableAux_eq]

/-- The bounded-index implementation reads the same tour as `follow`. -/
theorem followTable_eq [DecidableEq V] {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) (n : ℕ)
    (u : V) (rows : V → List E) (table : Vector (List E) N)
    (h : ∀ v, table[(vc v).val] = rows v) :
    (followTable G vc n u table).tour = follow G n u rows := by
  induction n generalizing u rows table with
  | zero => rfl
  | succ n ih =>
    cases he : rows u with
    | nil => simp [followTable,follow,h,he]
    | cons e tail =>
      simp only [followTable,follow,h,he,List.cons.injEq,true_and]
      apply ih
      intro v
      by_cases hv : v = u
      · simp [hv]
      · have hne : (vc u).val ≠ (vc v).val := fun eq => hv (vc.injective (Fin.ext eq.symm))
        simp [h,hv,hne]

theorem followTable_counts {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) (n : ℕ)
    (u : V) (table : Vector (List E) N) :
    let result := followTable G vc n u table
    result.writes = result.tour.length ∧ result.writes ≤ result.reads ∧ result.reads ≤ n := by
  induction n generalizing u table with
  | zero => simp [followTable]
  | succ n ih =>
    cases h : table[(vc u).val] with
    | nil => simp [followTable,h]
    | cons e tail =>
      have ⟨steps,le,limit⟩ := ih (G.dst e) (table.set (vc u).val tail)
      simpa [followTable,h,steps] using And.intro le limit

variable [DecidableEq V] [DecidableEq E]

private def deg (key : E → V) (S : Finset E) (v : V) := (S.filter fun e => key e = v).card

private theorem deg_erase {key : E → V} {S : Finset E} {e : E} (he : e ∈ S) (v : V) :
    deg key (S.erase e) v + (if key e = v then 1 else 0) = deg key S v := by
  unfold deg
  rw [Finset.filter_erase]
  by_cases h : key e = v
  · simpa [h] using Finset.card_erase_add_one (show e ∈ S.filter (fun f => key f = v) by simp [he,h])
  · simp [h, Finset.erase_eq_of_notMem, show e ∉ S.filter (fun f => key f = v) by simp [h]]

private structure Queues (G : ArcGraph V E) (root u : V) (parent : V → Option E)
    (S : Finset E) (rows : V → List E) : Prop where
  nodup : ∀ v, (rows v).Nodup
  mem : ∀ v e, e ∈ rows v ↔ e ∈ S ∧ G.src e = v
  final : ∀ v, v ≠ root → rows v ≠ [] → (rows v).getLast? = parent v
  bal : ∀ v, deg G.src S v + (if v=root then 1 else 0) =
    deg G.dst S v + (if v=u then 1 else 0)
  reaches : ∀ v, G.Reaches parent root v

private theorem Queues.card {G : ArcGraph V E} {r u p S rows} (h : Queues G r u p S rows) (v : V) :
    deg G.src S v = (rows v).length := by
  have e : (S.filter fun e => G.src e = v) = (rows v).toFinset := by
    ext e; simp [h.mem]
  rw [deg, e, List.toFinset_card_of_nodup (h.nodup v)]

private theorem Queues.stopped {G : ArcGraph V E} {r u p S rows} (h : Queues G r u p S rows)
    (empty : rows u = []) : u = r ∧ S = ∅ := by
  have zero : deg G.src S u = 0 := by rw [h.card u, empty]; rfl
  have ur : u = r := by
    by_contra hu
    have hb := h.bal u
    simp [hu, zero] at hb
  subst u
  have all_empty (v : V) : rows v = [] := by
    induction h.reaches v with
    | root => exact empty
    | @step v e hp _ ih =>
      by_contra ne
      have hv : v ≠ r := by intro he; exact ne (he ▸ empty)
      have hlast : (rows v).getLast? = some e := (h.final v hv ne).trans hp
      have hin : e ∈ rows v := List.mem_of_getLast? hlast
      have es := ((h.mem v e).mp hin).1
      have pos : 0 < deg G.dst S (G.dst e) := Finset.card_pos.mpr ⟨e,by simp [es]⟩
      have hb := h.bal (G.dst e)
      rw [h.card, ih] at hb
      simp only [List.length_nil] at hb
      omega
  refine ⟨rfl, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e he
  have him := (h.mem (G.src e) e).mpr ⟨he,rfl⟩
  simp [all_empty] at him

private theorem Queues.pop {G : ArcGraph V E} {r u p S rows} (h : Queues G r u p S rows)
    {e : E} {tail : List E} (head : rows u = e::tail) :
    Queues G r (G.dst e) p (S.erase e) (Function.update rows u tail) := by
  obtain ⟨es,src⟩ := (h.mem u e).mp (by simp [head])
  obtain ⟨en, hn⟩ := List.nodup_cons.mp (head ▸ h.nodup u)
  refine ⟨?_, ?_, ?_, ?_, h.reaches⟩
  · intro v; by_cases hv : v = u
    · subst v; simpa using hn
    · simpa [hv] using h.nodup v
  · intro v f
    by_cases hv : v = u
    · subst v
      have hh := h.mem u f
      rw [head] at hh
      by_cases hf : f = e
      · simp [hf,en]
      · simpa [hf] using hh
    · have hh := h.mem v f
      by_cases hf : f = e
      · subst f; have hv' : G.src e ≠ v := by rw [src]; exact Ne.symm hv
        simpa [hv,hv'] using hh
      · simpa [hf,hv] using hh
  · intro v vr ne
    by_cases hv : v = u
    · subst v
      simp only [Function.update_self] at ne ⊢
      have he := h.final u vr (by simp [head])
      rw [head] at he
      cases tail <;> simp_all
    · simpa [hv] using h.final v vr (by simpa [hv] using ne)
  · intro v
    have ho := deg_erase (key := G.src) es v
    have hi := deg_erase (key := G.dst) es v
    have hb := h.bal v
    rw [src] at ho
    rw [show (if u=v then 1 else 0 : ℕ) = (if v=u then 1 else 0) by by_cases hh : u=v <;> simp [hh, Ne.symm]] at ho
    rw [show (if G.dst e=v then 1 else 0 : ℕ) = (if v=G.dst e then 1 else 0) by
      by_cases hh : G.dst e = v <;> simp [hh, Ne.symm]] at hi
    omega


private theorem follow_spec {G : ArcGraph V E} {r u p S rows} (h : Queues G r u p S rows) :
    let l := follow G S.card u rows
    Walk G r u l ∧ exits G l = rows ∧ l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ S) := by
  generalize hn : S.card = n
  induction n generalizing u S rows with
  | zero =>
    have hs : S = ∅ := Finset.card_eq_zero.mp hn
    have empty v : rows v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      simpa [hs] using ((h.mem v e).mp he).1
    have hu := (h.stopped (empty u)).1
    subst u
    refine ⟨Walk.nil,funext (fun v => ?_), by simp [follow], ?_⟩
    · simp [follow,exits,empty]
    · simp [follow,hs]
  | succ n ih =>
    cases head : rows u with
    | nil =>
      have := (h.stopped head).2
      simp [this] at hn
    | cons e tail =>
      obtain ⟨hes,hs⟩ := (h.mem u e).mp (by simp [head])
      have hc := Finset.card_erase_add_one hes
      obtain ⟨hw,hr,hh,hm⟩ := ih (h.pop head) (by omega)
      let l := follow G n (G.dst e) (Function.update rows u tail)
      change Walk G r (G.dst e) l at hw
      change exits G l = Function.update rows u tail at hr
      change l.Nodup at hh
      change ∀ f, f ∈ l ↔ f ∈ S.erase e at hm
      simp only [follow,head]
      refine ⟨Eq.mp (congrArg (fun d => Walk G r d (e::l)) hs) (Walk.cons hw),funext (fun v => ?_),List.nodup_cons.mpr ⟨?_,hh⟩,?_⟩
      · by_cases hv : u=v
        · subst v
          have eq := congrFun hr u
          simpa [exits,hs,head] using congrArg (List.cons e) eq
        · have eq := congrFun hr v
          simpa [exits,hs,hv,Ne.symm hv] using eq
      · exact fun he => Finset.notMem_erase _ _ ((hm e).mp he)
      · intro f
        change f ∈ e::l ↔ f ∈ S
        rw [List.mem_cons,hm]
        by_cases he : f = e <;> simp [he,hes]

omit [DecidableEq E] in
private theorem replay {G : ArcGraph V E} {r u} {l : List E} (h : Walk G r u l) :
    follow G l.length u (exits G l) = l := by
  induction h with
  | nil => rfl
  | @cons e tail ht ih =>
    have head : exits G (e::tail) (G.src e) = e :: exits G tail (G.src e) := by simp [exits]
    have upd : Function.update (exits G (e::tail)) (G.src e) (exits G tail (G.src e)) =
        exits G tail := by
      funext v
      by_cases hv : v = G.src e
      · simp [hv]
      · simp [hv,Ne.symm hv, exits]
    simp only [List.length_cons, follow, head, upd, ih]

variable [Fintype E]

private theorem tour_from_orders {G : ArcGraph V E} {first : E}
    (balanced : ∀ v, (Finset.univ.filter fun e => G.src e = v).card =
      (Finset.univ.filter fun e => G.dst e = v).card)
    {rows : V → List E} (h : IsOrder G first rows) :
    let l := follow G (Fintype.card E) (G.src first) rows
    IsTour G first l ∧ exits G l = rows := by
  let r := G.src first
  have hq : Queues G r r (lastExit r rows) Finset.univ rows :=
    { nodup := h.nodup
      mem := by simpa using h.mem
      final := by intro v hv _; simp [lastExit,hv]
      bal := fun v => congrArg (· + (if v = r then 1 else 0)) (balanced v)
      reaches := h.reaches }
  let l := follow G (Fintype.card E) r rows
  obtain ⟨hw,hr,hn,hm⟩ := follow_spec hq
  refine ⟨⟨hn,fun e => (hm e).mpr (Finset.mem_univ _),?_,hw.chain,hw.last⟩,hr⟩
  · change l.head? = some first
    have eq := congrFun hr r
    change exits G l r = rows r at eq
    have hhead : (exits G l r).head? = some first := by rw [eq]; exact h.head
    cases hl : l with
    | nil => simp [hl,exits] at hhead
    | cons e tail =>
      have src := hw.head e (by change l.head? = some e; simp [hl])
      simpa [hl,exits,src] using hhead

private theorem follow_exits {G : ArcGraph V E} {first l} (h : IsTour G first l) :
    follow G (Fintype.card E) (G.src first) (exits G l) = l := by
  have hc : l.length = Fintype.card E := by
    have he : l.toFinset = Finset.univ := by ext e; simp [h.all e]
    rw [← List.toFinset_card_of_nodup h.nodup,he,Finset.card_univ]
  rw [← hc]
  have head := h.head
  cases l with
  | nil => simp at head
  | cons e tail =>
    have ef : e = first := by simpa using head
    subst e
    exact replay (walk_of_chain first tail h.chain h.close)

/-- The BEST correspondence. The queue at the root begins with `first`; at every other
vertex it ends with the parent edge of a spanning in-tree. The inverse reads each local
order directly from the tour, so the order of parallel edges is retained. -/
def tourEquiv (G : ArcGraph V E) (first : E)
    (balanced : ∀ v, (Finset.univ.filter fun e => G.src e = v).card =
      (Finset.univ.filter fun e => G.dst e = v).card)
    (positive : ∀ v, ∃ e, G.src e = v) :
    {rows // IsOrder G first rows} ≃ {l // IsTour G first l} where
  toFun q := ⟨follow G (Fintype.card E) (G.src first) q.val,
    by exact (tour_from_orders balanced q.property).1⟩
  invFun t := ⟨exits G t.val, by exact order_of_tour t.property positive⟩
  left_inv q := by exact Subtype.ext (tour_from_orders balanced q.property).2
  right_inv t := by exact Subtype.ext (follow_exits t.property)

/-- On valid orders the executable traversal emits the prescribed circuit, with
exactly one table read and one table write per edge. -/
theorem numbered_tour {N : ℕ} (G : ArcGraph V E) (first : E)
    (balanced : ∀ v, (Finset.univ.filter fun e => G.src e = v).card =
      (Finset.univ.filter fun e => G.dst e = v).card)
    (positive : ∀ v, ∃ e, G.src e = v) (vc : V ≃ Fin N) (orders : {q // IsOrder G first q}) :
    let output := followTable G vc (Fintype.card E) (G.src first)
      (Vector.ofFn (fun i => orders.val (vc.symm i)))
    output.tour = (tourEquiv G first balanced positive orders).val ∧
      output.reads = Fintype.card E ∧ output.writes = Fintype.card E := by
  obtain ⟨q,h⟩ := orders
  let arr := Vector.ofFn (fun i => q (vc.symm i))
  let t := tourEquiv G first balanced positive ⟨q,h⟩
  have he := followTable_eq G vc (Fintype.card E) (G.src first) q arr (fun v => by simp [arr])
  change (followTable G vc (Fintype.card E) (G.src first) arr).tour = t.val at he
  have hn : t.val.length = Fintype.card E := by
    have eq : t.val.toFinset = Finset.univ := by ext e; simp [t.property.all e]
    rw [← List.toFinset_card_of_nodup t.property.nodup,eq,Finset.card_univ]
  have ⟨hw,le,bound⟩ := followTable_counts G vc (Fintype.card E) (G.src first) arr
  rw [he,hn] at hw
  rw [hw] at le
  exact ⟨he,le_antisymm bound le,hw⟩

/-- Group a tour in one left-to-right pass over the input. Prepending to
one bucket per edge costs constant time. Reverse each bucket once at the end
to recover the order in which its vertex was visited. -/
def exitTable {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) (l : List E) : Vector (List E) N :=
  let buckets := l.foldl (fun (tab : Vector (List E) N) e =>
    let i := (vc (G.src e)).val
    tab.set i (e :: tab[i])) (Vector.replicate N [])
  buckets.map List.reverse

omit [DecidableEq E] [Fintype E] in
theorem exitTable_get {N : ℕ} (G : ArcGraph V E) (vc : V ≃ Fin N) (l : List E) (v : V) :
    (exitTable G vc l)[(vc v).val] = exits G l v := by
  let push := fun (tab : Vector (List E) N) (e : E) =>
    let i := (vc (G.src e)).val
    tab.set i (e :: tab[i])
  have aux (acc : Vector (List E) N) :
      ((l.foldl push acc)[(vc v).val]).reverse = acc[(vc v).val].reverse ++ exits G l v := by
    induction l generalizing acc with
    | nil => simp [exits]
    | cons e tail ih =>
      rw [List.foldl_cons, ih]
      by_cases hv : G.src e = v
      · simp [push, hv, exits]
      · have ne : (vc (G.src e)).val ≠ (vc v).val := fun h => hv (vc.injective (Fin.ext h))
        simp [push, ne, exits, hv]
  simpa [exitTable, push] using aux (Vector.replicate N [])

/-- Materialize all queues in vertex-number order. Both maps reconstruct
the same ordered rows at every vertex. -/
def orderTableEquiv {N : ℕ} (G : ArcGraph V E) (first : E) (vc : V ≃ Fin N) :
    {rows // IsOrder G first rows} ≃
      {tab : Vector (List E) N // IsOrder G first (fun v => tab[(vc v).val])} where
  toFun rows := ⟨Vector.ofFn (fun i => rows.val (vc.symm i)), by simpa using rows.property⟩
  invFun tab := ⟨fun v => tab.val[(vc v).val], tab.property⟩
  left_inv rows := by apply Subtype.ext; funext v; simp
  right_inv tab := by apply Subtype.ext; ext i hi; simp

/-- Construct the tour with an indexed queue table and recover the local
orders by grouping the tour once. The intermediate equivalence returns an
actual vector before any vertex lookups. The edge count can be supplied
without enumerating the edge type. -/
def indexedTourEquiv {N : ℕ} (G : ArcGraph V E) (first : E)
    (balanced : ∀ v, (Finset.univ.filter fun e => G.src e = v).card =
      (Finset.univ.filter fun e => G.dst e = v).card)
    (positive : ∀ v, ∃ e, G.src e = v) (vc : V ≃ Fin N) (edges : ℕ)
    (edgeCount : edges = Fintype.card E) :
    {rows // IsOrder G first rows} ≃ {l // IsTour G first l} := by
  let tables := orderTableEquiv G first vc
  let ref := tables.symm.trans (tourEquiv G first balanced positive)
  let forward (tab : {a : Vector (List E) N // IsOrder G first (fun v => a[(vc v).val])}) :=
    (followTable G vc edges (G.src first) tab.val).tour
  have fw (tab) : forward tab = (ref tab).val := by
    dsimp only [forward]
    rw [edgeCount]
    exact followTable_eq G vc _ _ _ tab.val (fun _ => rfl)
  let toTour tab : {l // IsTour G first l} := ⟨forward tab, (fw tab).symm ▸ (ref tab).property⟩
  let fromTour (t : {l // IsTour G first l}) :
      {a : Vector (List E) N // IsOrder G first (fun v => a[(vc v).val])} :=
    ⟨exitTable G vc t.val, by simpa only [exitTable_get] using order_of_tour t.property positive⟩
  have F (tab) : toTour tab = ref tab := Subtype.ext (fw tab)
  have B (t) : fromTour t = ref.symm t := by
    apply tables.symm.injective
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact Subtype.ext (funext (exitTable_get G vc t.val))
  exact tables.trans ⟨toTour, fromTour, fun q => by rw [B, F, Equiv.symm_apply_apply],
    fun t => by rw [F, B, Equiv.apply_symm_apply]⟩

theorem indexedTourEquiv_eq {N : ℕ} (G : ArcGraph V E) (first : E) (balanced positive)
    (vc : V ≃ Fin N) (edges : ℕ) (edgeCount : edges = Fintype.card E) :
    indexedTourEquiv G first balanced positive vc edges edgeCount = tourEquiv G first balanced positive := by
  apply Equiv.ext
  intro q
  subst edges
  exact Subtype.ext (numbered_tour G first balanced positive vc q).1

end DeBruijn.Best

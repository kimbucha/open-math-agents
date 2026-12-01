import FormalConjectures.ErdosProblems.«64»
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

/-!
# Girth-6 vs Short-Odd-Cycle Structural Reduction for Erdős Problem 64

Reduce the full Erdős–Gyárfás conjecture (`Erdos64.erdos_64`: every finite simple
graph with minimum degree at least 3 contains a simple cycle of length `2^k`, `k ≥ 2`)
to two mutually exclusive minimal-counterexample regimes:

* **`H1` (Girth ≥ 6):** No triangles and no pentagons, together with four global
  minimal-counterexample invariants:
  1. Strict Hall expansion (`|N_G(X)| > |X|` for every nonempty independent set `X`,
     via F₂ Chevalley–Warning strict halving, ruling out all bipartite graphs and
     all `α(G) ≥ n/2`),
  2. Universal power-of-2 distance paths (`G_{u=v}`: every pair at distance ≥ 3 is
     joined by a simple path of length `2^k`, `k ≥ 2`),
  3. Every edge lies on a simple cycle of length `2^k + 1` (`G / e`),
  4. Every vertex lies on a simple cycle of length `2^k + 2` (`G / N[v]`).

* **`H2` (Girth ∈ {3, 5}):** Contains a triangle or a pentagon, together with:
  1. Strict Hall expansion (`|N_G(X)| > |X|`),
  2. Universal power-of-2 distance paths (`G_{u=v}`),
  3. Every edge not in a triangle lies on a simple cycle of length `2^k + 1` (`G / e`),
  4. Pentagon-quotient 2-degeneracy: for every vertex-disjoint packing of degree-3
     pentagons, every nonempty subset of the quotient has a vertex of quotient-degree ≤ 2
     (ruling out all `C_5`-factors and all minimum-degree-3 pentagon-quotient cores),
  5. Triangle-quotient 2-degeneracy and triangle-dominated ban: for every vertex-disjoint
     packing of degree-3 triangles, the simple quotient is 2-degenerate and, whenever the
     packing is nonempty, the complement contains at least one edge.
-/

section
open SimpleGraph Finset MvPolynomial
open scoped Classical

namespace E64StrictHall

private def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem hasPow2Cycle_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (h : HasPow2Cycle G) : HasPow2Cycle H := by
  obtain ⟨k, v, c, hk, hc, hl⟩ := h
  exact ⟨k, iso v, c.map iso.toHom, hk, hc.map iso.injective, by simpa using hl⟩

theorem hasPow2Cycle_of_le {V : Type*} {G H : SimpleGraph V}
    (hle : G ≤ H) (h : HasPow2Cycle G) : HasPow2Cycle H := by
  obtain ⟨k, v, c, hk, hc, hl⟩ := h
  exact ⟨k, v, c.mapLe hle, hk, hc.mapLe hle, by simpa using hl⟩

theorem hasPow2Cycle_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : HasPow2Cycle (G.induce S)) : HasPow2Cycle G := by
  obtain ⟨k, v, c, hk, hc, hl⟩ := h
  let lift : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩

/- 1. C₄-freeness of any HasPow2Cycle-free graph -/

theorem no_c4 {V : Type*} (G : SimpleGraph V) (hno : ¬ HasPow2Cycle G)
    {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hua : G.Adj u a) (hav : G.Adj a v) (hvb : G.Adj v b) (hbu : G.Adj b u) : False := by
  have hau : a ≠ u := hua.ne.symm
  have hav_ne : a ≠ v := hav.ne
  have hbu_ne : b ≠ u := hbu.ne
  have hbv_ne : b ≠ v := hvb.ne.symm
  let c : G.Walk u u :=
    Walk.cons hua (Walk.cons hav (Walk.cons hvb (Walk.cons hbu Walk.nil)))
  apply hno
  refine ⟨2, u, c, le_rfl, ?_, by rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp [c], ?_⟩
  · rw [Walk.isTrail_def]
    simp [c, huv, huv.symm, hab, hau, hau.symm, hav_ne, hbu_ne, hbu_ne.symm, hbv_ne.symm]
  · simp [c, huv.symm, hab, hau, hav_ne, hbu_ne, hbv_ne.symm]

theorem common_neighbor_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hno : ¬ HasPow2Cycle G) {u v : V} (huv : u ≠ v) :
    ((G.neighborFinset u) ∩ (G.neighborFinset v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [mem_inter, mem_neighborFinset] at ha hb
  exact no_c4 G hno huv hab ha.1 ha.2.symm hb.2 hb.1.symm

/- 2. Bridge-Doubling Lemma -/

private def doubleGraph {V : Type*} (M : SimpleGraph V) (v₀ : V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => M.Adj u v
    | Sum.inr u, Sum.inr v => M.Adj u v
    | Sum.inl u, Sum.inr v => u = v₀ ∧ v = v₀
    | Sum.inr u, Sum.inl v => u = v₀ ∧ v = v₀
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact M.adj_symm h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact M.adj_symm h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl u => exact M.loopless.irrefl u h
    | inr u => exact M.loopless.irrefl u h⟩

private def isLeft {V : Type*} : V ⊕ V → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private def unsum {V : Type*} : V ⊕ V → V := Sum.elim id id

private lemma doubleGraph_bridge_parity {V : Type*} (M : SimpleGraph V) (v₀ : V) :
    ∀ {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y),
      (p.edges.count s(Sum.inl v₀, Sum.inr v₀)) % 2 = if isLeft x = isLeft y then 0 else 1 := by
  intro x y p
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.edges_cons, List.count_cons]
    have hstep : (s(a, b) == s(Sum.inl v₀, Sum.inr v₀)) = (isLeft a != isLeft b) := by
      cases a with
      | inl u =>
        cases b with
        | inl v => simp [isLeft]
        | inr v =>
          have h : u = v₀ ∧ v = v₀ := hab
          simp [isLeft, h.1, h.2]
      | inr u =>
        cases b with
        | inl v =>
          have h : u = v₀ ∧ v = v₀ := hab
          simp [isLeft, h.1, h.2, Sym2.eq_swap]
        | inr v => simp [isLeft]
    rw [hstep]
    cases ha : isLeft a <;> cases hb : isLeft b <;> cases hc : isLeft c <;>
      simp [hb, hc] at ih ⊢ <;> omega

private lemma doubleGraph_cycle_no_bridge {V : Type*} (M : SimpleGraph V) (v₀ : V)
    {x : V ⊕ V} (c : (doubleGraph M v₀).Walk x x) (hc : c.IsCycle) :
    s(Sum.inl v₀, Sum.inr v₀) ∉ c.edges := by
  have hpar := doubleGraph_bridge_parity M v₀ c
  simp only [↓reduceIte] at hpar
  have hle : c.edges.count s(Sum.inl v₀, Sum.inr v₀) ≤ 1 :=
    List.nodup_iff_count_le_one.mp hc.isTrail.edges_nodup _
  have hzero : c.edges.count s(Sum.inl v₀, Sum.inr v₀) = 0 := by omega
  exact List.count_eq_zero.mp hzero

private lemma doubleGraph_adj_unsum {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {a b : V ⊕ V} (hab : (doubleGraph M v₀).Adj a b)
    (hnb : s(a, b) ≠ s(Sum.inl v₀, Sum.inr v₀)) :
    M.Adj (unsum a) (unsum b) ∧ isLeft a = isLeft b := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact ⟨hab, rfl⟩
    | inr v =>
      exfalso; apply hnb
      have h : u = v₀ ∧ v = v₀ := hab
      rw [h.1, h.2]
  | inr u =>
    cases b with
    | inl v =>
      exfalso; apply hnb
      have h : u = v₀ ∧ v = v₀ := hab
      rw [h.1, h.2, Sym2.eq_swap]
    | inr v => exact ⟨hab, rfl⟩

private def projectWalk {V : Type*} {M : SimpleGraph V} {v₀ : V} :
    ∀ {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y),
      s(Sum.inl v₀, Sum.inr v₀) ∉ p.edges → M.Walk (unsum x) (unsum y)
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons hab p, hnb =>
    let hne : s(_, _) ≠ s(Sum.inl v₀, Sum.inr v₀) := fun h => hnb (by simp [Walk.edges_cons, h])
    Walk.cons (doubleGraph_adj_unsum hab hne).1
      (projectWalk p (fun hm => hnb (by simp [Walk.edges_cons, hm])))

private lemma projectWalk_length {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y)
    (hnb : s(Sum.inl v₀, Sum.inr v₀) ∉ p.edges) :
    (projectWalk p hnb).length = p.length := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    simp [projectWalk, ih]

private lemma projectWalk_support {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y)
    (hnb : s(Sum.inl v₀, Sum.inr v₀) ∉ p.edges) :
    (projectWalk p hnb).support = p.support.map unsum := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    simp [projectWalk, ih]

private lemma projectWalk_edges {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y)
    (hnb : s(Sum.inl v₀, Sum.inr v₀) ∉ p.edges) :
    (projectWalk p hnb).edges = p.edges.map (Sym2.map unsum) := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    simp [projectWalk, ih]

private lemma walk_same_side_of_no_bridge {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {x y : V ⊕ V} (p : (doubleGraph M v₀).Walk x y)
    (hnb : s(Sum.inl v₀, Sum.inr v₀) ∉ p.edges) :
    ∀ z ∈ p.support, isLeft z = isLeft x := by
  induction p with
  | nil => intro z hz; simp at hz; subst hz; rfl
  | @cons a b c hab p ih =>
    have hne : s(a, b) ≠ s(Sum.inl v₀, Sum.inr v₀) := fun h => hnb (by simp [Walk.edges_cons, h])
    have hs : isLeft a = isLeft b := (doubleGraph_adj_unsum hab hne).2
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact (ih (fun hm => hnb (by simp [Walk.edges_cons, hm])) z hz).trans hs.symm

private lemma unsum_inj_same_side {V : Type*} {a b : V ⊕ V}
    (hs : isLeft a = isLeft b) (hu : unsum a = unsum b) : a = b := by
  cases a <;> cases b <;> simp [isLeft, unsum] at hs hu ⊢ <;> exact hu

private lemma projectWalk_isCycle {V : Type*} {M : SimpleGraph V} {v₀ : V}
    {x : V ⊕ V} (c : (doubleGraph M v₀).Walk x x) (hc : c.IsCycle)
    (hnb : s(Sum.inl v₀, Sum.inr v₀) ∉ c.edges) :
    (projectWalk c hnb).IsCycle := by
  have hside := walk_same_side_of_no_bridge c hnb
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, projectWalk_edges]
    apply List.Nodup.map_on _ hc.1.edges_nodup
    intro e₁ he₁ e₂ he₂ heq
    rcases e₁ with ⟨a₁, b₁⟩
    rcases e₂ with ⟨a₂, b₂⟩
    have ha₁ : isLeft a₁ = isLeft x := hside a₁ (Walk.fst_mem_support_of_mem_edges c he₁)
    have hb₁ : isLeft b₁ = isLeft x := hside b₁ (Walk.snd_mem_support_of_mem_edges c he₁)
    have ha₂ : isLeft a₂ = isLeft x := hside a₂ (Walk.fst_mem_support_of_mem_edges c he₂)
    have hb₂ : isLeft b₂ = isLeft x := hside b₂ (Walk.snd_mem_support_of_mem_edges c he₂)
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨unsum_inj_same_side (ha₁.trans ha₂.symm) h1,
                    unsum_inj_same_side (hb₁.trans hb₂.symm) h2⟩
    · exact Or.inr ⟨unsum_inj_same_side (ha₁.trans hb₂.symm) h1,
                    unsum_inj_same_side (hb₁.trans ha₂.symm) h2⟩
  · intro hnil
    have hl := projectWalk_length c hnb
    rw [hnil, Walk.length_nil] at hl
    cases c with
    | nil => exact hc.2.1 rfl
    | cons _ _ => simp at hl
  · rw [projectWalk_support, ← List.map_tail]
    apply List.Nodup.map_on _ hc.2.2
    intro a ha b hb hab
    exact unsum_inj_same_side
      ((hside a (List.mem_of_mem_tail ha)).trans (hside b (List.mem_of_mem_tail hb)).symm) hab

theorem bridge_double_has_pow2 {n : ℕ}
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    {V : Type*} [Fintype V] (M : SimpleGraph V) (v₀ : V)
    (hcard : 2 * Fintype.card V < n)
    (hdeg₀ : 2 ≤ M.degree v₀)
    (hdeg : ∀ v, v ≠ v₀ → 3 ≤ M.degree v) :
    HasPow2Cycle M := by
  let D := doubleGraph M v₀
  have hDmin : 3 ≤ D.minDegree := by
    have : Nonempty (V ⊕ V) := ⟨Sum.inl v₀⟩
    apply D.le_minDegree_of_forall_le_degree
    rintro (u | u)
    · by_cases hu : u = v₀
      · subst u
        have hsub : insert (Sum.inr v₀) ((M.neighborFinset v₀).map ⟨Sum.inl, Sum.inl_injective⟩) ⊆
            D.neighborFinset (Sum.inl v₀) := by
          intro x hx
          simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at hx ⊢
          rcases hx with rfl | ⟨w, hw, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact hw
        have hnot : Sum.inr v₀ ∉ (M.neighborFinset v₀).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        calc 3 ≤ M.degree v₀ + 1 := by omega
          _ = (M.neighborFinset v₀).card + 1 := by rw [M.card_neighborFinset_eq_degree v₀]
          _ = ((M.neighborFinset v₀).map ⟨Sum.inl, Sum.inl_injective⟩).card + 1 := by rw [card_map]
          _ = (insert (Sum.inr v₀) ((M.neighborFinset v₀).map ⟨Sum.inl, Sum.inl_injective⟩)).card :=
              (card_insert_of_notMem hnot).symm
          _ ≤ (D.neighborFinset (Sum.inl v₀)).card := card_le_card hsub
          _ = D.degree (Sum.inl v₀) := D.card_neighborFinset_eq_degree (Sum.inl v₀)
      · have hsub : (M.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
            D.neighborFinset (Sum.inl u) := by
          intro x hx
          simp only [mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at hx ⊢
          obtain ⟨w, hw, rfl⟩ := hx
          exact hw
        calc 3 ≤ M.degree u := hdeg u hu
          _ = (M.neighborFinset u).card := (M.card_neighborFinset_eq_degree u).symm
          _ = ((M.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩).card := (card_map _).symm
          _ ≤ (D.neighborFinset (Sum.inl u)).card := card_le_card hsub
          _ = D.degree (Sum.inl u) := D.card_neighborFinset_eq_degree (Sum.inl u)
    · by_cases hu : u = v₀
      · subst u
        have hsub : insert (Sum.inl v₀) ((M.neighborFinset v₀).map ⟨Sum.inr, Sum.inr_injective⟩) ⊆
            D.neighborFinset (Sum.inr v₀) := by
          intro x hx
          simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at hx ⊢
          rcases hx with rfl | ⟨w, hw, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact hw
        have hnot : Sum.inl v₀ ∉ (M.neighborFinset v₀).map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        calc 3 ≤ M.degree v₀ + 1 := by omega
          _ = (M.neighborFinset v₀).card + 1 := by rw [M.card_neighborFinset_eq_degree v₀]
          _ = ((M.neighborFinset v₀).map ⟨Sum.inr, Sum.inr_injective⟩).card + 1 := by rw [card_map]
          _ = (insert (Sum.inl v₀) ((M.neighborFinset v₀).map ⟨Sum.inr, Sum.inr_injective⟩)).card :=
              (card_insert_of_notMem hnot).symm
          _ ≤ (D.neighborFinset (Sum.inr v₀)).card := card_le_card hsub
          _ = D.degree (Sum.inr v₀) := D.card_neighborFinset_eq_degree (Sum.inr v₀)
      · have hsub : (M.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆
            D.neighborFinset (Sum.inr u) := by
          intro x hx
          simp only [mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at hx ⊢
          obtain ⟨w, hw, rfl⟩ := hx
          exact hw
        calc 3 ≤ M.degree u := hdeg u hu
          _ = (M.neighborFinset u).card := (M.card_neighborFinset_eq_degree u).symm
          _ = ((M.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩).card := (card_map _).symm
          _ ≤ (D.neighborFinset (Sum.inr u)).card := card_le_card hsub
          _ = D.degree (Sum.inr u) := D.card_neighborFinset_eq_degree (Sum.inr u)
  let e := (Fintype.equivFin (V ⊕ V)).symm
  let D' := D.comap e
  let iso : D' ≃g D := SimpleGraph.Iso.comap e D
  have hcardD : Fintype.card (V ⊕ V) < n := by rw [Fintype.card_sum]; omega
  have hD'min : 3 ≤ D'.minDegree := hDmin.trans iso.minDegree_eq.ge
  obtain ⟨k, x, c, hk, hc, hl⟩ := hasPow2Cycle_of_iso iso (hminimal D' hcardD hD'min)
  have hnb := doubleGraph_cycle_no_bridge M v₀ c hc
  exact ⟨k, unsum x, projectWalk c hnb, hk, projectWalk_isCycle c hc hnb,
    (projectWalk_length c hnb).trans hl⟩

/- 3. Exact 2-Subdivision Lifting Lemma -/

private def subdivGraph {V : Type*} (A B : Finset V) (F : V → V → Prop) : SimpleGraph B where
  Adj y₁ y₂ := y₁ ≠ y₂ ∧ ∃ a ∈ A, F a y₁.val ∧ F a y₂.val
  symm := ⟨fun _ _ ⟨hne, a, ha, h1, h2⟩ => ⟨hne.symm, a, ha, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem subdivGraph_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (hno : ¬ HasPow2Cycle G)
    (A B : Finset V) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    (hF_deg : ∀ a ∈ A, (B.filter (F a)).card = 0 ∨ (B.filter (F a)).card = 2)
    (y : B) :
    (subdivGraph A B F).degree y = (A.filter (fun a => F a y.val)).card := by
  rw [← (subdivGraph A B F).card_neighborFinset_eq_degree y]
  symm
  have hpair : ∀ a ∈ A.filter (fun a => F a y.val),
      ∃ y' : B, y' ≠ y ∧ F a y'.val := by
    intro a ha
    rw [mem_filter] at ha
    have hmem : y.val ∈ B.filter (F a) := mem_filter.mpr ⟨y.property, ha.2⟩
    have hpos : 0 < (B.filter (F a)).card := Finset.card_pos.mpr ⟨y.val, hmem⟩
    have h2 : (B.filter (F a)).card = 2 := by
      rcases hF_deg a ha.1 with h0 | h2
      · omega
      · exact h2
    have herase : ((B.filter (F a)).erase y.val).card = 1 := by
      rw [card_erase_of_mem hmem, h2]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((B.filter (F a)).erase y.val).card)
    rw [mem_erase, mem_filter] at hw
    exact ⟨⟨w, hw.2.1⟩, fun heq => hw.1 (congrArg Subtype.val heq), hw.2.2⟩
  refine Finset.card_bij
    (fun a ha => Classical.choose (hpair a ha)) ?_ ?_ ?_
  · intro a ha
    have hspec := Classical.choose_spec (hpair a ha)
    rw [mem_neighborFinset]
    exact ⟨hspec.1.symm, a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, hspec.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hs₁ := Classical.choose_spec (hpair a₁ ha₁)
    have hs₂ := Classical.choose_spec (hpair a₂ ha₂)
    rw [heq] at hs₁
    have hyne : y.val ≠ (Classical.choose (hpair a₂ ha₂)).val :=
      fun h => hs₂.1 (Subtype.ext h.symm)
    have h1 := (hF_adj a₁ y.val (mem_filter.mp ha₁).2).2.2
    have h2 := (hF_adj a₁ _ hs₁.2).2.2
    have h3 := (hF_adj a₂ _ hs₂.2).2.2
    have h4 := (hF_adj a₂ y.val (mem_filter.mp ha₂).2).2.2
    exact no_c4 G hno hyne hne h1.symm h2 h3.symm h4
  · intro y' hy'
    rw [mem_neighborFinset] at hy'
    obtain ⟨hne, a, haA, hFy, hFy'⟩ := hy'
    have ha : a ∈ A.filter (fun a => F a y.val) := mem_filter.mpr ⟨haA, hFy⟩
    refine ⟨a, ha, ?_⟩
    have hspec := Classical.choose_spec (hpair a ha)
    have h2 : (B.filter (F a)).card = 2 := by
      rcases hF_deg a haA with h0 | h2
      · exfalso
        have : 0 < (B.filter (F a)).card := Finset.card_pos.mpr ⟨y.val, mem_filter.mpr ⟨y.property, hFy⟩⟩
        omega
      · exact h2
    have herase : ((B.filter (F a)).erase y.val).card ≤ 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨y.property, hFy⟩), h2]
    have hm1 : (Classical.choose (hpair a ha)).val ∈ (B.filter (F a)).erase y.val :=
      mem_erase.mpr ⟨fun h => hspec.1 (Subtype.ext h), mem_filter.mpr ⟨(Classical.choose (hpair a ha)).property, hspec.2⟩⟩
    have hm2 : y'.val ∈ (B.filter (F a)).erase y.val :=
      mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), mem_filter.mpr ⟨y'.property, hFy'⟩⟩
    exact Subtype.ext (Finset.card_le_one.mp herase _ hm1 _ hm2)

private lemma subdiv_mid_unique {V : Type*} (G : SimpleGraph V) (hno : ¬ HasPow2Cycle G)
    (A B : Finset V) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    {y₁ y₂ : B} (hne : y₁ ≠ y₂) {a₁ a₂ : V}
    (h11 : F a₁ y₁.val) (h12 : F a₁ y₂.val) (h21 : F a₂ y₁.val) (h22 : F a₂ y₂.val) :
    a₁ = a₂ := by
  by_contra ha
  exact no_c4 G hno (fun h => hne (Subtype.ext h)) ha
    (hF_adj a₁ y₁.val h11).2.2.symm (hF_adj a₁ y₂.val h12).2.2
    (hF_adj a₂ y₂.val h22).2.2.symm (hF_adj a₂ y₁.val h21).2.2

private lemma subdiv_mid_pair_unique {V : Type*} (A B : Finset V) (F : V → V → Prop)
    (hF_deg : ∀ a ∈ A, (B.filter (F a)).card = 0 ∨ (B.filter (F a)).card = 2)
    {a : V} (ha : a ∈ A) {y₁ y₂ z₁ z₂ : B} (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
    (hy1 : F a y₁.val) (hy2 : F a y₂.val) (hz1 : F a z₁.val) (hz2 : F a z₂.val) :
    s(y₁, y₂) = s(z₁, z₂) := by
  have h2 : (B.filter (F a)).card = 2 := by
    rcases hF_deg a ha with h0 | h2
    · exfalso
      have : 0 < (B.filter (F a)).card := Finset.card_pos.mpr ⟨y₁.val, mem_filter.mpr ⟨y₁.property, hy1⟩⟩
      omega
    · exact h2
  have hsub : ({y₁.val, y₂.val} : Finset V) ⊆ B.filter (F a) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_filter.mpr ⟨y₁.property, hy1⟩
    · exact mem_filter.mpr ⟨y₂.property, hy2⟩
  have hpair_card : ({y₁.val, y₂.val} : Finset V).card = 2 :=
    card_pair (fun h => hy (Subtype.ext h))
  have heq_set : ({y₁.val, y₂.val} : Finset V) = B.filter (F a) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have mz1 : z₁.val ∈ ({y₁.val, y₂.val} : Finset V) := heq_set ▸ mem_filter.mpr ⟨z₁.property, hz1⟩
  have mz2 : z₂.val ∈ ({y₁.val, y₂.val} : Finset V) := heq_set ▸ mem_filter.mpr ⟨z₂.property, hz2⟩
  simp only [mem_insert, mem_singleton] at mz1 mz2
  rw [Sym2.eq_iff]
  rcases mz1 with h1 | h1 <;> rcases mz2 with h2' | h2'
  · exfalso; exact hz (Subtype.ext (h1.trans h2'.symm))
  · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2'.symm⟩
  · exact Or.inr ⟨Subtype.ext h2'.symm, Subtype.ext h1.symm⟩
  · exfalso; exact hz (Subtype.ext (h1.trans h2'.symm))

private noncomputable def liftSubdivWalk {V : Type*} (G : SimpleGraph V) (A B : Finset V) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b) :
    ∀ {u w : B}, (subdivGraph A B F).Walk u w → G.Walk u.val w.val
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons h p =>
    let a := Classical.choose h.2
    let ha := Classical.choose_spec h.2
    Walk.cons (hF_adj a _ ha.2.1).2.2.symm
      (Walk.cons (hF_adj a _ ha.2.2).2.2 (liftSubdivWalk G A B F hF_adj p))

private lemma liftSubdivWalk_length {V : Type*} (G : SimpleGraph V) (A B : Finset V)
    (F : V → V → Prop) (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    {u w : B} (p : (subdivGraph A B F).Walk u w) :
    (liftSubdivWalk G A B F hF_adj p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [liftSubdivWalk, ih]; omega

private lemma liftSubdivWalk_support_tail_mem {V : Type*} (G : SimpleGraph V)
    (A B : Finset V) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    {u w : B} (p : (subdivGraph A B F).Walk u w) {z : V}
    (hz : z ∈ (liftSubdivWalk G A B F hF_adj p).support.tail) :
    (∃ hb : z ∈ B, (⟨z, hb⟩ : B) ∈ p.support.tail) ∨
    (z ∈ A ∧ ∃ y₁ y₂ : B, y₁ ≠ y₂ ∧ s(y₁, y₂) ∈ p.edges ∧ F z y₁.val ∧ F z y₂.val) := by
  induction p with
  | nil => simp [liftSubdivWalk] at hz
  | @cons x y t h p ih =>
    simp only [liftSubdivWalk, Walk.support_cons, List.tail_cons] at hz
    rw [← Walk.cons_tail_support (liftSubdivWalk G A B F hF_adj p)] at hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · right
      have ha := Classical.choose_spec h.2
      exact ⟨ha.1, x, y, h.1, by simp [Walk.edges_cons], ha.2.1, ha.2.2⟩
    · left
      exact ⟨y.property, by simp [Walk.support_cons]⟩
    · rcases ih hz with ⟨hb, hm⟩ | ⟨haA, y₁, y₂, hne, he, h1, h2⟩
      · left; exact ⟨hb, by simp [Walk.support_cons, List.mem_of_mem_tail hm]⟩
      · right; exact ⟨haA, y₁, y₂, hne, by simp [Walk.edges_cons, he], h1, h2⟩

private lemma liftSubdivWalk_edges_mem {V : Type*} (G : SimpleGraph V)
    (A B : Finset V) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    {u w : B} (p : (subdivGraph A B F).Walk u w) {e : Sym2 V}
    (he : e ∈ (liftSubdivWalk G A B F hF_adj p).edges) :
    ∃ (a : V) (y₁ y₂ : B), a ∈ A ∧ y₁ ≠ y₂ ∧ s(y₁, y₂) ∈ p.edges ∧
      F a y₁.val ∧ F a y₂.val ∧ (e = s(y₁.val, a) ∨ e = s(a, y₂.val)) := by
  induction p with
  | nil => simp [liftSubdivWalk] at he
  | @cons x y t h p ih =>
    simp only [liftSubdivWalk, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · have ha := Classical.choose_spec h.2
      exact ⟨_, x, y, ha.1, h.1, by simp [Walk.edges_cons], ha.2.1, ha.2.2, Or.inl rfl⟩
    · have ha := Classical.choose_spec h.2
      exact ⟨_, x, y, ha.1, h.1, by simp [Walk.edges_cons], ha.2.1, ha.2.2, Or.inr rfl⟩
    · obtain ⟨a, y₁, y₂, haA, hne, hpe, h1, h2, hside⟩ := ih he
      exact ⟨a, y₁, y₂, haA, hne, by simp [Walk.edges_cons, hpe], h1, h2, hside⟩

theorem lift_2subdiv_pow2 {V : Type*} (G : SimpleGraph V) (hno : ¬ HasPow2Cycle G)
    (A B : Finset V) (hdisj : Disjoint A B) (F : V → V → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    (hF_deg : ∀ a ∈ A, (B.filter (F a)).card = 0 ∨ (B.filter (F a)).card = 2) :
    ¬ HasPow2Cycle (subdivGraph A B F) := by
  rintro ⟨k, v, c, hk, hc, hl⟩
  apply hno
  refine ⟨k + 1, v.val, liftSubdivWalk G A B F hF_adj c, by omega, ?_, ?_⟩
  · have hnodup_edges : ∀ {u w : B} (p : (subdivGraph A B F).Walk u w),
        p.edges.Nodup → (liftSubdivWalk G A B F hF_adj p).edges.Nodup := by
      intro u w p
      induction p with
      | nil => intro _; simp [liftSubdivWalk]
      | @cons x y t h p ih =>
        intro hnd
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        simp only [liftSubdivWalk, Walk.edges_cons, List.nodup_cons]
        have ha := Classical.choose_spec h.2
        refine ⟨?_, ?_, ih hnd.2⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨?_, ?_⟩
          · rw [Sym2.eq_iff]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Finset.disjoint_left.mp hdisj ha.1 (h1 ▸ x.property)
            · exact h.1 (Subtype.ext h1)
          · intro hmem
            obtain ⟨a', y₁, y₂, ha', hne, hpe, h1, h2, hside⟩ :=
              liftSubdivWalk_edges_mem G A B F hF_adj p hmem
            have haeq : Classical.choose h.2 = a' := by
              rcases hside with heq | heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨hx1, ha1⟩ | ⟨hxa, hax⟩
                · exact ha1
                · exfalso; exact Finset.disjoint_left.mp hdisj ha' (hxa ▸ x.property)
              · rcases heq with ⟨hxa, hax⟩ | ⟨hx2, ha2⟩
                · exfalso; exact Finset.disjoint_left.mp hdisj ha' (hxa ▸ x.property)
                · exact ha2
            subst haeq
            have hseq := subdiv_mid_pair_unique A B F hF_deg ha.1 h.1 hne ha.2.1 ha.2.2 h1 h2
            exact hnd.1 (hseq ▸ hpe)
        · intro hmem
          obtain ⟨a', y₁, y₂, ha', hne, hpe, h1, h2, hside⟩ :=
            liftSubdivWalk_edges_mem G A B F hF_adj p hmem
          have haeq : Classical.choose h.2 = a' := by
            rcases hside with heq | heq <;> rw [Sym2.eq_iff] at heq
            · rcases heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exfalso; exact Finset.disjoint_left.mp hdisj ha.1 (h1' ▸ y₁.property)
              · exact h1'
            · rcases heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact h1'
              · exfalso; exact Finset.disjoint_left.mp hdisj ha.1 (h1' ▸ y₂.property)
          subst haeq
          have hseq := subdiv_mid_pair_unique A B F hF_deg ha.1 h.1 hne ha.2.1 ha.2.2 h1 h2
          exact hnd.1 (hseq ▸ hpe)
    have hnodup_supp : ∀ {u w : B} (p : (subdivGraph A B F).Walk u w),
        p.support.tail.Nodup → p.edges.Nodup →
        (liftSubdivWalk G A B F hF_adj p).support.tail.Nodup := by
      intro u w p
      induction p with
      | nil => intro _ _; simp [liftSubdivWalk]
      | @cons x y t h p ih =>
        intro hns hne
        rw [Walk.support_cons, List.tail_cons] at hns
        have hns_tail : p.support.tail.Nodup := by
          cases p with
          | nil => simp
          | cons _ _ => exact (List.nodup_cons.mp hns).2
        have hy_not_tail : y ∉ p.support.tail := by
          cases p with
          | nil => simp
          | cons _ _ => exact (List.nodup_cons.mp hns).1
        rw [Walk.edges_cons, List.nodup_cons] at hne
        have ha := Classical.choose_spec h.2
        simp only [liftSubdivWalk, Walk.support_cons, List.tail_cons]
        rw [← Walk.cons_tail_support (liftSubdivWalk G A B F hF_adj p), List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih hns_tail hne.2⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨fun heq => Finset.disjoint_left.mp hdisj ha.1 (heq.symm ▸ y.property), ?_⟩
          intro hmem
          rcases liftSubdivWalk_support_tail_mem G A B F hF_adj p hmem with
            ⟨hb, _⟩ | ⟨_, y₁, y₂, hne12, hpe, h1, h2⟩
          · exact Finset.disjoint_left.mp hdisj ha.1 hb
          · have hseq := subdiv_mid_pair_unique A B F hF_deg ha.1 h.1 hne12 ha.2.1 ha.2.2 h1 h2
            exact hne.1 (hseq ▸ hpe)
        · intro hmem
          rcases liftSubdivWalk_support_tail_mem G A B F hF_adj p hmem with
            ⟨hb, hm⟩ | ⟨haA, _⟩
          · exact hy_not_tail hm
          · exact Finset.disjoint_left.mp hdisj haA y.property
    rw [Walk.isCycle_def] at hc ⊢
    refine ⟨⟨hnodup_edges c hc.1.edges_nodup⟩, ?_,
            hnodup_supp c hc.2.2 hc.1.edges_nodup⟩
    intro hnil
    have hlen := liftSubdivWalk_length G A B F hF_adj c
    rw [hnil, Walk.length_nil] at hlen
    cases c with
    | nil => exact hc.2.1 rfl
    | cons _ _ => simp at hlen
  · rw [liftSubdivWalk_length, hl, pow_succ, mul_comm]

/- 4. F₂ Chevalley–Warning Engine on Bipartite Subgraphs -/

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma totalDegree_sum_X_le_one {σ : Type*} (s : Finset σ) :
    (∑ e ∈ s, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum s _).trans ?_
  rw [Finset.sup_le_iff]
  intro e _
  exact (MvPolynomial.totalDegree_X e).le

private lemma totalDegree_quad_le_two {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    ((∑ e ∈ s, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))) +
      ∑ p ∈ s.powersetCard 2, ∏ e ∈ p, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((totalDegree_sum_X_le_one s).trans (by omega)) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro p hp
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  calc (∏ e ∈ p, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))).totalDegree
      ≤ ∑ e ∈ p, (MvPolynomial.X e : MvPolynomial σ (ZMod 2)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd p _
    _ ≤ ∑ _e ∈ p, 1 := Finset.sum_le_sum fun e _ => (MvPolynomial.totalDegree_X e).le
    _ = 2 := by simp [hp2]

private lemma eval_sum_X_eq_card {σ : Type*} (s : Finset σ) (v : σ → ZMod 2) :
    MvPolynomial.eval v (∑ e ∈ s, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))) =
      ((s.filter (fun e => v e = 1)).card : ZMod 2) := by
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [MvPolynomial.eval_X]
  rcases zmod2_eq_zero_or_one (v e) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

private lemma eval_sum_powersetCard2_eq_choose {σ : Type*} [DecidableEq σ]
    (s : Finset σ) (v : σ → ZMod 2) :
    MvPolynomial.eval v
      (∑ p ∈ s.powersetCard 2, ∏ e ∈ p, (MvPolynomial.X e : MvPolynomial σ (ZMod 2))) =
      (((s.filter (fun e => v e = 1)).card.choose 2 : ℕ) : ZMod 2) := by
  let S := s.filter (fun e => v e = 1)
  have hcard : S.card.choose 2 = (S.powersetCard 2).card := (Finset.card_powersetCard 2 S).symm
  rw [hcard, map_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hsub : S.powersetCard 2 ⊆ s.powersetCard 2 :=
    Finset.powersetCard_mono (Finset.filter_subset _ s)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_prod]
    apply Finset.prod_eq_one
    intro e he
    have heS : e ∈ S := (Finset.mem_powersetCard.mp hp).1 he
    simp [(Finset.mem_filter.mp heS).2]
  · intro p hp hnot
    rw [map_prod]
    have hnotSub : ¬ p ⊆ S := fun hps =>
      hnot (Finset.mem_powersetCard.mpr ⟨hps, (Finset.mem_powersetCard.mp hp).2⟩)
    obtain ⟨e, hep, henotS⟩ := Finset.not_subset.mp hnotSub
    have hes : e ∈ s := (Finset.mem_powersetCard.mp hp).1 hep
    have hv0 : v e = 0 := by
      rcases zmod2_eq_zero_or_one (v e) with h0 | h1
      · exact h0
      · exfalso; exact henotS (Finset.mem_filter.mpr ⟨hes, h1⟩)
    exact Finset.prod_eq_zero hep (by simp [hv0])

private lemma zmod2_quad_zero_imp (k : ℕ)
    (h : ((k : ZMod 2) + ((k.choose 2 : ℕ) : ZMod 2)) = 0) :
    k = 0 ∨ 3 ≤ k := by
  by_contra hbad
  push Not at hbad
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl <;> revert h <;> decide

theorem chevalley_warning_bipartite_core {V : Type*} [DecidableEq V]
    (X Y_active : Finset V)
    (EB : Finset (V × V))
    (hdegX : ∀ x ∈ X, (EB.filter (fun e => e.1 = x)).card ≤ 3)
    (Eban : Finset (V × V)) (hEban : Eban ⊆ EB)
    (hdeg_lt : X.card + 2 * Y_active.card + Eban.card < EB.card) :
    ∃ F : Finset (V × V), F ⊆ EB ∧ F.Nonempty ∧ Disjoint F Eban ∧
      (∀ x ∈ X, (F.filter (fun e => e.1 = x)).card = 0 ∨ (F.filter (fun e => e.1 = x)).card = 2) ∧
      (∀ y ∈ Y_active, (F.filter (fun e => e.2 = y)).card = 0 ∨ 3 ≤ (F.filter (fun e => e.2 = y)).card) := by
  let σ := { e : V × V // e ∈ EB }
  let ι := { x : V // x ∈ X } ⊕ { y : V // y ∈ Y_active } ⊕ { e : V × V // e ∈ Eban }
  let Ex (x : V) : Finset σ := Finset.univ.filter (fun e : σ => e.val.1 = x)
  let Ey (y : V) : Finset σ := Finset.univ.filter (fun e : σ => e.val.2 = y)
  let f : ι → MvPolynomial σ (ZMod 2)
    | Sum.inl x => ∑ e ∈ Ex x.val, MvPolynomial.X e
    | Sum.inr (Sum.inl y) =>
        (∑ e ∈ Ey y.val, MvPolynomial.X e) +
        ∑ p ∈ (Ey y.val).powersetCard 2, ∏ e ∈ p, MvPolynomial.X e
    | Sum.inr (Sum.inr e) => MvPolynomial.X ⟨e.val, hEban e.property⟩
  have hsum_lt : (∑ i : ι, (f i).totalDegree) < Fintype.card σ := by
    have hcardσ : Fintype.card σ = EB.card := Fintype.card_coe EB
    rw [hcardσ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ x : { x : V // x ∈ X }, (f (Sum.inl x)).totalDegree) ≤ X.card := by
      calc (∑ x : { x : V // x ∈ X }, (f (Sum.inl x)).totalDegree)
          ≤ ∑ _x : { x : V // x ∈ X }, 1 :=
            Finset.sum_le_sum fun x _ => totalDegree_sum_X_le_one (Ex x.val)
        _ = X.card := by simp
    have h2 : (∑ y : { y : V // y ∈ Y_active }, (f (Sum.inr (Sum.inl y))).totalDegree) ≤ 2 * Y_active.card := by
      calc (∑ y : { y : V // y ∈ Y_active }, (f (Sum.inr (Sum.inl y))).totalDegree)
          ≤ ∑ _y : { y : V // y ∈ Y_active }, 2 :=
            Finset.sum_le_sum fun y _ => totalDegree_quad_le_two (Ey y.val)
        _ = 2 * Y_active.card := by simp [mul_comm]
    have h3 : (∑ e : { e : V × V // e ∈ Eban }, (f (Sum.inr (Sum.inr e))).totalDegree) ≤ Eban.card := by
      calc (∑ e : { e : V × V // e ∈ Eban }, (f (Sum.inr (Sum.inr e))).totalDegree)
          ≤ ∑ _e : { e : V × V // e ∈ Eban }, 1 :=
            Finset.sum_le_sum fun e _ => (MvPolynomial.totalDegree_X _).le
        _ = Eban.card := by simp
    omega
  have hdvd : 2 ∣ Fintype.card { v : σ → ZMod 2 // ∀ i : ι, MvPolynomial.eval v (f i) = 0 } :=
    char_dvd_card_solutions_of_fintype_sum_lt 2 hsum_lt
  have hzero_sol : ∀ i : ι, MvPolynomial.eval (0 : σ → ZMod 2) (f i) = 0 := by
    rintro (x | y | e)
    · simp [f]
    · simp only [f, map_add, map_sum, map_prod, eval_X, Pi.zero_apply, sum_const_zero, zero_add]
      apply Finset.sum_eq_zero
      intro p hp
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      exact Finset.prod_eq_zero he₀ rfl
    · simp [f]
  have hcard_ge_two : 2 ≤ Fintype.card { v : σ → ZMod 2 // ∀ i : ι, MvPolynomial.eval v (f i) = 0 } := by
    have hpos : 0 < Fintype.card { v : σ → ZMod 2 // ∀ i : ι, MvPolynomial.eval v (f i) = 0 } :=
      Fintype.card_pos_iff.mpr ⟨⟨0, hzero_sol⟩⟩
    obtain ⟨m, hm⟩ := hdvd
    omega
  have hne_exists : ∃ v : σ → ZMod 2, v ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval v (f i) = 0 := by
    obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, hne⟩ := Fintype.one_lt_card_iff.mp
      (by omega : 1 < Fintype.card { v : σ → ZMod 2 // ∀ i : ι, MvPolynomial.eval v (f i) = 0 })
    by_cases h1 : v₁ = 0
    · refine ⟨v₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm)), hv₂⟩
    · exact ⟨v₁, h1, hv₁⟩
  obtain ⟨v, hv_ne, hv_sol⟩ := hne_exists
  let F : Finset (V × V) := (Finset.univ.filter (fun e : σ => v e = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hF_sub : F ⊆ EB := by
    intro e he
    simp only [F, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at he
    obtain ⟨e', _, rfl⟩ := he
    exact e'.property
  have hF_mem : ∀ e : σ, e.val ∈ F ↔ v e = 1 := by
    intro e
    simp only [F, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', hval⟩
      have : e' = e := Subtype.ext hval
      exact this ▸ he'
    · intro hv1; exact ⟨e, hv1, rfl⟩
  have hF_nonempty : F.Nonempty := by
    have : ∃ e : σ, v e ≠ 0 := Function.ne_iff.mp hv_ne
    obtain ⟨e, he⟩ := this
    have hv1 : v e = 1 := (zmod2_eq_zero_or_one (v e)).resolve_left he
    exact ⟨e.val, (hF_mem e).mpr hv1⟩
  have hF_disj : Disjoint F Eban := by
    rw [Finset.disjoint_left]
    intro e heF heBan
    have h0 := hv_sol (Sum.inr (Sum.inr ⟨e, heBan⟩))
    simp only [f, eval_X] at h0
    have h1 := (hF_mem ⟨e, hEban heBan⟩).mp heF
    rw [h0] at h1
    exact zero_ne_one h1
  have hcardX_eq : ∀ x : V, (F.filter (fun e => e.1 = x)).card = ((Ex x).filter (fun e => v e = 1)).card := by
    intro x
    refine Finset.card_bij (fun e he => ⟨e, hF_sub (mem_filter.mp he).1⟩) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.2⟩, (hF_mem ⟨e, hF_sub he.1⟩).mp he.1⟩
    · intro e₁ _ e₂ _ heq; exact congrArg Subtype.val heq
    · intro e he
      rw [mem_filter, mem_filter] at he
      exact ⟨e.val, mem_filter.mpr ⟨(hF_mem e).mpr he.2, he.1.2⟩, rfl⟩
  have hcardY_eq : ∀ y : V, (F.filter (fun e => e.2 = y)).card = ((Ey y).filter (fun e => v e = 1)).card := by
    intro y
    refine Finset.card_bij (fun e he => ⟨e, hF_sub (mem_filter.mp he).1⟩) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.2⟩, (hF_mem ⟨e, hF_sub he.1⟩).mp he.1⟩
    · intro e₁ _ e₂ _ heq; exact congrArg Subtype.val heq
    · intro e he
      rw [mem_filter, mem_filter] at he
      exact ⟨e.val, mem_filter.mpr ⟨(hF_mem e).mpr he.2, he.1.2⟩, rfl⟩
  refine ⟨F, hF_sub, hF_nonempty, hF_disj, ?_, ?_⟩
  · intro x hx
    have h0 := hv_sol (Sum.inl ⟨x, hx⟩)
    simp only [f] at h0
    rw [eval_sum_X_eq_card, ← hcardX_eq x] at h0
    have hle3 : (F.filter (fun e => e.1 = x)).card ≤ 3 :=
      (card_le_card (Finset.filter_subset_filter _ hF_sub)).trans (hdegX x hx)
    have hdvd2 : 2 ∣ (F.filter (fun e => e.1 = x)).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp h0
    omega
  · intro y hy
    have h0 := hv_sol (Sum.inr (Sum.inl ⟨y, hy⟩))
    simp only [f, map_add] at h0
    rw [eval_sum_X_eq_card, eval_sum_powersetCard2_eq_choose, ← hcardY_eq y] at h0
    exact zmod2_quad_zero_imp _ h0

/- 5. Universal One-Sided Bipartite Strict-Halving & Strict Hall Expansion -/

private lemma toClassicalDeg {α : Type*} {s : Finset α} {P : α → Prop} [d : DecidablePred P]
    (h : (@Finset.filter α P d s).card = 0 ∨ (@Finset.filter α P d s).card = 2) :
    (@Finset.filter α P (fun x => Classical.propDecidable (P x)) s).card = 0 ∨
    (@Finset.filter α P (fun x => Classical.propDecidable (P x)) s).card = 2 := by
  convert h

private lemma filter_card_eq_classical {α : Type*} {s : Finset α} {P : α → Prop} [d : DecidablePred P] :
    (@Finset.filter α P (fun x => Classical.propDecidable (P x)) s).card =
    (@Finset.filter α P d s).card := by
  congr 1
  ext x
  simp

private lemma subdiv_induce_false_minDeg3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (F : Fin n → Fin n → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    (hF_deg : ∀ a ∈ A, (B.filter (F a)).card = 0 ∨ (B.filter (F a)).card = 2)
    (S : Finset B) (hSne : S.Nonempty) (hSlt : S.card < n)
    (hSdeg : ∀ y : S, 3 ≤ ((subdivGraph A B F).induce (S : Set B)).degree y) : False := by
  let M := (subdivGraph A B F).induce (S : Set B)
  have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hMmin : 3 ≤ M.minDegree := M.le_minDegree_of_forall_le_degree 3 hSdeg
  let e := (Fintype.equivFin S).symm
  let M' := M.comap e
  let iso : M' ≃g M := SimpleGraph.Iso.comap e M
  have hcard : Fintype.card S < n := by simpa using hSlt
  have hM'min : 3 ≤ M'.minDegree := hMmin.trans iso.minDegree_eq.ge
  have hpowM : HasPow2Cycle M := hasPow2Cycle_of_iso iso (hminimal M' hcard hM'min)
  exact lift_2subdiv_pow2 G hno A B hdisj F hF_adj hF_deg (hasPow2Cycle_of_induce hpowM)

private lemma subdiv_induce_false_P1 {n : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (F : Fin n → Fin n → Prop)
    (hF_adj : ∀ a b, F a b → a ∈ A ∧ b ∈ B ∧ G.Adj a b)
    (hF_deg : ∀ a ∈ A, (B.filter (F a)).card = 0 ∨ (B.filter (F a)).card = 2)
    (S : Finset B) (hS2lt : 2 * S.card < n) (v₀ : S)
    (hdeg₀ : 2 ≤ ((subdivGraph A B F).induce (S : Set B)).degree v₀)
    (hdeg : ∀ v : S, v ≠ v₀ → 3 ≤ ((subdivGraph A B F).induce (S : Set B)).degree v) : False := by
  let M := (subdivGraph A B F).induce (S : Set B)
  have hcard2 : 2 * Fintype.card S < n := by simpa using hS2lt
  have hpowM : HasPow2Cycle M := bridge_double_has_pow2 hminimal M v₀ hcard2 hdeg₀ hdeg
  exact lift_2subdiv_pow2 G hno A B hdisj F hF_adj hF_deg (hasPow2Cycle_of_induce hpowM)

private lemma induce_degree_eq_inter {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Finset V) (y : S) :
    (H.induce (S : Set V)).degree y = (H.neighborFinset y.val ∩ S).card := by
  rw [← (H.induce (S : Set V)).card_neighborFinset_eq_degree y]
  have hmap : ((H.induce (S : Set V)).neighborFinset y).map ⟨Subtype.val, Subtype.val_injective⟩ =
      H.neighborFinset y.val ∩ S := by
    ext w
    simp only [mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk, mem_inter]
    constructor
    · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
      exact ⟨hadj, hw'⟩
    · rintro ⟨hadj, hwS⟩
      exact ⟨⟨w, hwS⟩, hadj, rfl⟩
  rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]

private lemma induce_degree_eq_of_closed {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Finset V) (y : S)
    (hclosed : ∀ w : V, H.Adj y.val w → w ∈ S) :
    (H.induce (S : Set V)).degree y = H.degree y.val := by
  rw [induce_degree_eq_inter, ← H.card_neighborFinset_eq_degree y.val]
  congr 1
  ext w
  simp only [mem_inter, mem_neighborFinset, and_iff_left_iff_imp]
  exact hclosed w

private lemma induce_degree_ge_sub_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Finset V) (y : S) (z : V)
    (hclosed : ∀ w : V, H.Adj y.val w → w ∈ S ∨ w = z) :
    H.degree y.val - 1 ≤ (H.induce (S : Set V)).degree y := by
  rw [induce_degree_eq_inter, ← H.card_neighborFinset_eq_degree y.val]
  have hsub : (H.neighborFinset y.val).erase z ⊆ H.neighborFinset y.val ∩ S := by
    intro w hw
    rw [mem_erase, mem_neighborFinset] at hw
    rw [mem_inter, mem_neighborFinset]
    exact ⟨hw.2, (hclosed w hw.2).resolve_right hw.1⟩
  calc (H.neighborFinset y.val).card - 1
      ≤ ((H.neighborFinset y.val).erase z).card := Finset.pred_card_le_card_erase
    _ ≤ (H.neighborFinset y.val ∩ S).card := card_le_card hsub

/-- **THEOREM (UNIVERSAL ONE-SIDED BIPARTITE STRICT-HALVING):**
In any minimum-order counterexample `G` to `Erdos64.erdos_64`, there are NO disjoint sets
`X, Y ⊆ Fin n` with `X.Nonempty`, `Y.card ≤ X.card`, and `∀ x ∈ X, 3 ≤ (Y ∩ G.neighborFinset x).card`. -/
theorem bipartite_one_sided_strict_halving {n : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (X Y : Finset (Fin n)) (hdisj : Disjoint X Y) (hXne : X.Nonempty)
    (hcard_le : Y.card ≤ X.card)
    (hdeg3 : ∀ x ∈ X, 3 ≤ (Y ∩ G.neighborFinset x).card) : False := by
  have hXY_le : X.card + Y.card ≤ n := by
    have := Finset.card_le_univ (X ∪ Y)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
    exact this
  -- Trim every x ∈ X to exactly 3 neighbors in Y
  let T (x : Fin n) : Finset (Fin n) :=
    if hx : x ∈ X then Classical.choose (Finset.exists_subset_card_eq (hdeg3 x hx)) else ∅
  have hT_sub : ∀ x ∈ X, T x ⊆ Y ∩ G.neighborFinset x := by
    intro x hx
    simp only [T, dif_pos hx]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg3 x hx))).1
  have hT_card : ∀ x ∈ X, (T x).card = 3 := by
    intro x hx
    simp only [T, dif_pos hx]
    exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg3 x hx))).2
  let pairMap (x : Fin n) : Fin n ↪ Fin n × Fin n :=
    ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩
  let EB : Finset (Fin n × Fin n) :=
    X.biUnion (fun x => (T x).map (pairMap x))
  have hEB_mem : ∀ e : Fin n × Fin n, e ∈ EB ↔ e.1 ∈ X ∧ e.2 ∈ T e.1 := by
    intro ⟨a, b⟩
    simp only [EB, pairMap, mem_biUnion, mem_map]
    constructor
    · rintro ⟨x, hx, y, hy, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx, hy⟩
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have hEB_prop : ∀ e ∈ EB, e.1 ∈ X ∧ e.2 ∈ Y ∧ G.Adj e.1 e.2 := by
    intro e he
    rw [hEB_mem] at he
    have h2 := hT_sub e.1 he.1 he.2
    rw [mem_inter, mem_neighborFinset] at h2
    exact ⟨he.1, h2.1, h2.2⟩
  have hEB_degX : ∀ x ∈ X, (EB.filter (fun e => e.1 = x)).card = 3 := by
    intro x hx
    rw [← hT_card x hx]
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro e he; rw [mem_filter, hEB_mem] at he; exact he.2 ▸ he.1.2
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_filter] at he₁ he₂
      exact Prod.ext (he₁.2.trans he₂.2.symm) heq
    · intro y hy; exact ⟨(x, y), mem_filter.mpr ⟨(hEB_mem (x, y)).mpr ⟨hx, hy⟩, rfl⟩, rfl⟩
  have hEB_card : EB.card = 3 * X.card := by
    have hbi : EB.card = ∑ x ∈ X, ((T x).map (pairMap x)).card := by
      apply Finset.card_biUnion
      intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [pairMap, mem_map] at he1 he2
      obtain ⟨y₁, _, rfl⟩ := he1
      obtain ⟨y₂, _, h2⟩ := he2
      exact hne (Prod.mk.inj h2).1.symm
    rw [hbi]
    calc ∑ x ∈ X, ((T x).map (pairMap x)).card
        = ∑ x ∈ X, (T x).card := Finset.sum_congr rfl fun x _ => card_map _
      _ = ∑ _x ∈ X, 3 := Finset.sum_congr rfl fun x hx => hT_card x hx
      _ = 3 * X.card := by simp [mul_comm]
  -- Helper converting F ⊆ EB into predicate Fp
  have hcard_F_X : ∀ (F : Finset (Fin n × Fin n)), F ⊆ EB → ∀ a ∈ X,
      (Y.filter (fun b => (a, b) ∈ F)).card = (F.filter (fun e => e.1 = a)).card := by
    intro F hF a _
    refine Finset.card_bij (fun b _ => (a, b)) ?_ ?_ ?_
    · intro b hb; rw [mem_filter] at hb; exact mem_filter.mpr ⟨hb.2, rfl⟩
    · intro b₁ _ b₂ _ heq; exact (Prod.mk.inj heq).2
    · intro e he; rw [mem_filter] at he
      exact ⟨e.2, mem_filter.mpr ⟨(hEB_prop e (hF he.1)).2.1, he.2 ▸ he.1⟩, Prod.ext he.2.symm rfl⟩
  have hcard_F_Y : ∀ (F : Finset (Fin n × Fin n)), F ⊆ EB → ∀ b ∈ Y,
      (X.filter (fun a => (a, b) ∈ F)).card = (F.filter (fun e => e.2 = b)).card := by
    intro F hF b _
    refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
    · intro a ha; rw [mem_filter] at ha; exact mem_filter.mpr ⟨ha.2, rfl⟩
    · intro a₁ _ a₂ _ heq; exact (Prod.mk.inj heq).1
    · intro e he; rw [mem_filter] at he
      exact ⟨e.1, mem_filter.mpr ⟨(hEB_prop e (hF he.1)).1, he.2 ▸ he.1⟩, Prod.ext rfl he.2.symm⟩
  -- Split Case 1 (Y.card < X.card) vs Y.card = X.card
  by_cases hlt : Y.card < X.card
  · -- Case 1: Y.card < X.card
    have hdeg_lt : X.card + 2 * Y.card + (∅ : Finset (Fin n × Fin n)).card < EB.card := by
      rw [hEB_card, card_empty]; omega
    obtain ⟨F, hFsub, hFne, _, hFX, hFY⟩ := chevalley_warning_bipartite_core X Y EB
      (fun x hx => (hEB_degX x hx).le) ∅ (empty_subset _) hdeg_lt
    let Fp : Fin n → Fin n → Prop := fun a b => (a, b) ∈ F
    have hFp_adj : ∀ a b, Fp a b → a ∈ X ∧ b ∈ Y ∧ G.Adj a b := fun a b h => hEB_prop (a, b) (hFsub h)
    have hFp_degX_raw : ∀ a ∈ X, (Y.filter (Fp a)).card = 0 ∨ (Y.filter (Fp a)).card = 2 := by
      intro a ha; rw [hcard_F_X F hFsub a ha]; exact hFX a ha
    have hFp_degX := fun a ha => toClassicalDeg (hFp_degX_raw a ha)
    let S : Finset Y := Finset.univ.filter (fun y : Y => 3 ≤ (F.filter (fun e => e.2 = y.val)).card)
    have hSne : S.Nonempty := by
      obtain ⟨e, he⟩ := hFne
      have hyY : e.2 ∈ Y := (hEB_prop e (hFsub he)).2.1
      have hpos : 0 < (F.filter (fun e' => e'.2 = e.2)).card :=
        Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      have h3 : 3 ≤ (F.filter (fun e' => e'.2 = e.2)).card := (hFY e.2 hyY).resolve_left (by omega)
      exact ⟨⟨e.2, hyY⟩, mem_filter.mpr ⟨mem_univ _, h3⟩⟩
    have hSlt : S.card < n := by
      have h1 : S.card ≤ Y.card := by
        calc S.card ≤ (Finset.univ : Finset Y).card := card_le_card (subset_univ S)
          _ = Y.card := by simp
      omega
    apply subdiv_induce_false_minDeg3 G hno hminimal X Y hdisj Fp hFp_adj hFp_degX S hSne hSlt
    intro y
    rw [induce_degree_eq_of_closed (subdivGraph X Y Fp) S y]
    · rw [subdivGraph_degree G hno X Y Fp hFp_adj hFp_degX y.val, filter_card_eq_classical,
          hcard_F_Y F hFsub y.val.val y.val.property]
      exact (mem_filter.mp y.property).2
    · intro w hadj
      obtain ⟨_, a, haX, _, hFaw⟩ := hadj
      have hpos : 0 < (F.filter (fun e => e.2 = w.val)).card :=
        Finset.card_pos.mpr ⟨(a, w.val), mem_filter.mpr ⟨hFaw, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, (hFY w.val w.property).resolve_left (by omega)⟩
  · -- Now Y.card = X.card
    have hcard_eq : Y.card = X.card := by omega
    by_cases hnotreg : ∃ y₀ ∈ Y, (EB.filter (fun e => e.2 = y₀)).card ≤ 2
    · -- Case 2: Some y₀ ∈ Y has deg_{EB}(y₀) ≤ 2
      obtain ⟨y₀, hy₀Y, hy₀_le2⟩ := hnotreg
      -- Choose Eban of size ≤ 1 leaving ≤ 1 edge incident to y₀
      have hban_ex : ∃ Eban : Finset (Fin n × Fin n), Eban ⊆ EB ∧ Eban.card ≤ 1 ∧
          ((EB.filter (fun e => e.2 = y₀)) \ Eban).card ≤ 1 := by
        by_cases hle1 : (EB.filter (fun e => e.2 = y₀)).card ≤ 1
        · exact ⟨∅, empty_subset _, by simp, by simpa using hle1⟩
        · have hpos : 0 < (EB.filter (fun e => e.2 = y₀)).card := by omega
          obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
          refine ⟨{e₁}, singleton_subset_iff.mpr (mem_filter.mp he₁).1, by simp, ?_⟩
          rw [sdiff_singleton_eq_erase, card_erase_of_mem he₁]
          omega
      obtain ⟨Eban, hEban_sub, hEban_le1, hrem_le1⟩ := hban_ex
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
      have hdeg_lt : X.card + 2 * (Y.erase y₀).card + Eban.card < EB.card := by
        rw [hEB_card, card_erase_of_mem hy₀Y, hcard_eq]; omega
      obtain ⟨F, hFsub, hFne, hFdisj, hFX, hFY⟩ := chevalley_warning_bipartite_core X (Y.erase y₀) EB
        (fun x hx => (hEB_degX x hx).le) Eban hEban_sub hdeg_lt
      have hFy₀_le1 : (F.filter (fun e => e.2 = y₀)).card ≤ 1 := by
        have hsub : F.filter (fun e => e.2 = y₀) ⊆ (EB.filter (fun e => e.2 = y₀)) \ Eban := by
          intro e he
          rw [mem_filter] at he
          rw [mem_sdiff, mem_filter]
          exact ⟨⟨hFsub he.1, he.2⟩, Finset.disjoint_left.mp hFdisj he.1⟩
        exact (card_le_card hsub).trans hrem_le1
      let Fp : Fin n → Fin n → Prop := fun a b => (a, b) ∈ F
      have hFp_adj : ∀ a b, Fp a b → a ∈ X ∧ b ∈ Y ∧ G.Adj a b := fun a b h => hEB_prop (a, b) (hFsub h)
      have hFp_degX_raw : ∀ a ∈ X, (Y.filter (Fp a)).card = 0 ∨ (Y.filter (Fp a)).card = 2 := by
        intro a ha; rw [hcard_F_X F hFsub a ha]; exact hFX a ha
      have hFp_degX := fun a ha => toClassicalDeg (hFp_degX_raw a ha)
      let S : Finset Y := Finset.univ.filter
        (fun y : Y => y.val ≠ y₀ ∧ 3 ≤ (F.filter (fun e => e.2 = y.val)).card)
      have hSne : S.Nonempty := by
        obtain ⟨⟨a, b⟩, hab⟩ := hFne
        have haX : a ∈ X := (hEB_prop (a, b) (hFsub hab)).1
        have h2 : (Y.filter (Fp a)).card = 2 := by
          have hpos : 0 < (Y.filter (Fp a)).card :=
            Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨(hEB_prop (a, b) (hFsub hab)).2.1, hab⟩⟩
          exact (hFp_degX_raw a haX).resolve_left (by omega)
        have hpos_ne : 0 < ((Y.filter (Fp a)).erase y₀).card := by
          have := Finset.pred_card_le_card_erase (s := Y.filter (Fp a)) (a := y₀)
          omega
        obtain ⟨b', hb'⟩ := Finset.card_pos.mp hpos_ne
        rw [mem_erase, mem_filter] at hb'
        have hpos_b' : 0 < (F.filter (fun e => e.2 = b')).card :=
          Finset.card_pos.mpr ⟨(a, b'), mem_filter.mpr ⟨hb'.2.2, rfl⟩⟩
        have h3 : 3 ≤ (F.filter (fun e => e.2 = b')).card :=
          (hFY b' (mem_erase.mpr ⟨hb'.1, hb'.2.1⟩)).resolve_left (by omega)
        exact ⟨⟨b', hb'.2.1⟩, mem_filter.mpr ⟨mem_univ _, hb'.1, h3⟩⟩
      have hS2lt : 2 * S.card < n := by
        have hsub : S ⊆ (Finset.univ : Finset Y).erase ⟨y₀, hy₀Y⟩ := by
          intro y hy
          rw [mem_filter] at hy
          exact mem_erase.mpr ⟨fun h => hy.2.1 (congrArg Subtype.val h), mem_univ _⟩
        have hSc : S.card ≤ Y.card - 1 := by
          calc S.card ≤ ((Finset.univ : Finset Y).erase ⟨y₀, hy₀Y⟩).card := card_le_card hsub
            _ = Y.card - 1 := by rw [card_erase_of_mem (mem_univ _)]; simp
        omega
      -- Every y ∈ S has degree ≥ 3 in subdivGraph, and at most one neighbor of y₀ drops to ≥ 2
      have hdeg_y₀_le1 : (subdivGraph X Y Fp).degree ⟨y₀, hy₀Y⟩ ≤ 1 := by
        rw [subdivGraph_degree G hno X Y Fp hFp_adj hFp_degX ⟨y₀, hy₀Y⟩, filter_card_eq_classical,
            hcard_F_Y F hFsub y₀ hy₀Y]
        exact hFy₀_le1
      have hv₀_ex : ∃ v₀ : S,
          2 ≤ ((subdivGraph X Y Fp).induce (S : Set Y)).degree v₀ ∧
          ∀ v : S, v ≠ v₀ → 3 ≤ ((subdivGraph X Y Fp).induce (S : Set Y)).degree v := by
        have hclosed_y₀ : ∀ (y : S) (w : Y), (subdivGraph X Y Fp).Adj y.val w → w ∈ S ∨ w = ⟨y₀, hy₀Y⟩ := by
          intro y w hadj
          by_cases hw : w.val = y₀
          · exact Or.inr (Subtype.ext hw)
          · left
            obtain ⟨_, a, _, _, hFaw⟩ := hadj
            have hpos : 0 < (F.filter (fun e => e.2 = w.val)).card :=
              Finset.card_pos.mpr ⟨(a, w.val), mem_filter.mpr ⟨hFaw, rfl⟩⟩
            exact mem_filter.mpr ⟨mem_univ _, hw, (hFY w.val (mem_erase.mpr ⟨hw, w.property⟩)).resolve_left (by omega)⟩
        by_cases hnbr : ∃ w : S, (subdivGraph X Y Fp).Adj ⟨y₀, hy₀Y⟩ w.val
        · obtain ⟨v₀, hv₀⟩ := hnbr
          refine ⟨v₀, ?_, ?_⟩
          · have hge := induce_degree_ge_sub_one (subdivGraph X Y Fp) S v₀ ⟨y₀, hy₀Y⟩ (hclosed_y₀ v₀)
            rw [subdivGraph_degree G hno X Y Fp hFp_adj hFp_degX v₀.val, filter_card_eq_classical,
                hcard_F_Y F hFsub v₀.val.val v₀.val.property] at hge
            have h3 := (mem_filter.mp v₀.property).2.2
            omega
          · intro v hvne
            rw [induce_degree_eq_of_closed (subdivGraph X Y Fp) S v]
            · rw [subdivGraph_degree G hno X Y Fp hFp_adj hFp_degX v.val, filter_card_eq_classical,
                  hcard_F_Y F hFsub v.val.val v.val.property]
              exact (mem_filter.mp v.property).2.2
            · intro w hadj
              rcases hclosed_y₀ v w hadj with hwS | rfl
              · exact hwS
              · exfalso
                have hm1 : v.val ∈ (subdivGraph X Y Fp).neighborFinset ⟨y₀, hy₀Y⟩ :=
                  (mem_neighborFinset _ _ _).mpr ((subdivGraph X Y Fp).adj_symm hadj)
                have hm2 : v₀.val ∈ (subdivGraph X Y Fp).neighborFinset ⟨y₀, hy₀Y⟩ :=
                  (mem_neighborFinset _ _ _).mpr hv₀
                have hle1 : ((subdivGraph X Y Fp).neighborFinset ⟨y₀, hy₀Y⟩).card ≤ 1 := by
                  rw [(subdivGraph X Y Fp).card_neighborFinset_eq_degree]; exact hdeg_y₀_le1
                exact hvne (Subtype.ext (Finset.card_le_one.mp hle1 _ hm1 _ hm2))
        · push Not at hnbr
          let v₀ : S := ⟨hSne.choose, hSne.choose_spec⟩
          have hall3 : ∀ v : S, 3 ≤ ((subdivGraph X Y Fp).induce (S : Set Y)).degree v := by
            intro v
            rw [induce_degree_eq_of_closed (subdivGraph X Y Fp) S v]
            · rw [subdivGraph_degree G hno X Y Fp hFp_adj hFp_degX v.val, filter_card_eq_classical,
                  hcard_F_Y F hFsub v.val.val v.val.property]
              exact (mem_filter.mp v.property).2.2
            · intro w hadj
              rcases hclosed_y₀ v w hadj with hwS | rfl
              · exact hwS
              · exact absurd ((subdivGraph X Y Fp).adj_symm hadj) (hnbr v)
          exact ⟨v₀, (by omega : 2 ≤ 3).trans (hall3 v₀), fun v _ => hall3 v⟩
      obtain ⟨v₀, hdeg₀, hdeg⟩ := hv₀_ex
      exact subdiv_induce_false_P1 G hno hminimal X Y hdisj Fp hFp_adj hFp_degX S hS2lt v₀ hdeg₀ hdeg
    · -- Case 3: Y.card = X.card and EVERY y ∈ Y has deg_{EB}(y) = 3!
      push Not at hnotreg
      have hEB_degY : ∀ y ∈ Y, (EB.filter (fun e => e.2 = y)).card = 3 := by
        have hsum_eq : ∑ y ∈ Y, (EB.filter (fun e => e.2 = y)).card = EB.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext e
            simp only [mem_biUnion, mem_filter]
            exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.2, (hEB_prop e he).2.1, he, rfl⟩⟩
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro e he1 he2
            exact hne ((mem_filter.mp he1).2.symm.trans (mem_filter.mp he2).2)
        have hsum_ge : ∑ y ∈ Y, (EB.filter (fun e => e.2 = y)).card = ∑ _y ∈ Y, 3 := by
          rw [hsum_eq, hEB_card, Finset.sum_const, smul_eq_mul, mul_comm, hcard_eq]
        intro y hy
        have hge3 : ∀ z ∈ Y, 3 ≤ (EB.filter (fun e => e.2 = z)).card := fun z hz => hnotreg z hz
        by_contra hne3
        have hgt3 : 3 < (EB.filter (fun e => e.2 = y)).card := by have := hge3 y hy; omega
        have hstrict : ∑ _z ∈ Y, 3 < ∑ z ∈ Y, (EB.filter (fun e => e.2 = z)).card :=
          Finset.sum_lt_sum (fun z hz => hge3 z hz) ⟨y, hy, hgt3⟩
        omega
      -- Step 3.0: Prove 7 ≤ X.card (from C₄-freeness of 3-regular bipartite B')
      have hX_ge7 : 7 ≤ X.card := by
        obtain ⟨x₀, hx₀X⟩ := hXne
        let N1 : Finset (Fin n) := T x₀
        have hN1_card : N1.card = 3 := hT_card x₀ hx₀X
        have hN1_sub : N1 ⊆ Y := fun y hy => (mem_inter.mp (hT_sub x₀ hx₀X hy)).1
        let N2 (y : Fin n) : Finset (Fin n) := (X.erase x₀).filter (fun x => (x, y) ∈ EB)
        have hN2_card : ∀ y ∈ N1, (N2 y).card = 2 := by
          intro y hy
          have hyY : y ∈ Y := hN1_sub hy
          have h3 : (X.filter (fun x => (x, y) ∈ EB)).card = 3 := by
            rw [hcard_F_Y EB (Subset.refl _) y hyY]; exact hEB_degY y hyY
          have hx0m : x₀ ∈ X.filter (fun x => (x, y) ∈ EB) :=
            mem_filter.mpr ⟨hx₀X, (hEB_mem (x₀, y)).mpr ⟨hx₀X, hy⟩⟩
          have heq : N2 y = (X.filter (fun x => (x, y) ∈ EB)).erase x₀ := by
            ext x; simp only [N2, mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem hx0m, h3]
        have hN2_disj : Set.PairwiseDisjoint (N1 : Set (Fin n)) N2 := by
          intro y₁ hy₁ y₂ hy₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [N2, mem_filter, mem_erase] at hx1 hx2
          have h1 := (hEB_prop (x₀, y₁) ((hEB_mem _).mpr ⟨hx₀X, hy₁⟩)).2.2
          have h2 := (hEB_prop (x, y₁) hx1.2).2.2
          have h3 := (hEB_prop (x, y₂) hx2.2).2.2
          have h4 := (hEB_prop (x₀, y₂) ((hEB_mem _).mpr ⟨hx₀X, hy₂⟩)).2.2
          exact no_c4 G hno hx1.1.1.symm hne h1 h2.symm h3 h4.symm
        have hU_sub : N1.biUnion N2 ⊆ X.erase x₀ := by
          intro x hx
          rw [mem_biUnion] at hx
          obtain ⟨y, _, hxy⟩ := hx
          exact (mem_filter.mp hxy).1
        have hU_card : (N1.biUnion N2).card = 6 := by
          rw [Finset.card_biUnion hN2_disj]
          calc ∑ y ∈ N1, (N2 y).card = ∑ _y ∈ N1, 2 := Finset.sum_congr rfl fun y hy => hN2_card y hy
            _ = 6 := by simp [hN1_card]
        have herase : (X.erase x₀).card = X.card - 1 := card_erase_of_mem hx₀X
        have hle := card_le_card hU_sub
        omega
      -- Define the ZMod 2 linear map L : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)
      let L : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2) :=
        { toFun := fun s y => ∑ x : X, if (x.val, y.val) ∈ EB then s x else 0
          map_add' := fun s₁ s₂ => by
            ext y; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
          map_smul' := fun c s => by
            ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp }
      have hL_eq_card : ∀ (s : X → ZMod 2) (y : Y),
          L s y = ((Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ s x = 1)).card : ZMod 2) := by
        intro s y
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hm : (x.val, y.val) ∈ EB
        · rcases zmod2_eq_zero_or_one (s x) with h0 | h1
          · simp [hm, h0]
          · simp [hm, h1]
        · simp [hm]
      have hcard_X_eq_filter : ∀ (s : X → ZMod 2) (y : Y),
          (X.filter (fun x => (x, y.val) ∈ EB ∧ ∃ hx : x ∈ X, s ⟨x, hx⟩ = 1)).card =
          (Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ s x = 1)).card := by
        intro s y
        refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; rw [mem_filter] at hx
          obtain ⟨hxX, he, _, hs⟩ := hx
          exact mem_filter.mpr ⟨mem_univ _, he, hs⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro x hx; rw [mem_filter] at hx
          exact ⟨x.val, mem_filter.mpr ⟨x.property, hx.2.1, x.property, hx.2.2⟩, rfl⟩
      have hdegY_le3 : ∀ (P : Fin n → Prop) (y : Y),
          (X.filter (fun x => (x, y.val) ∈ EB ∧ P x)).card ≤ 3 := by
        intro P y
        calc (X.filter (fun x => (x, y.val) ∈ EB ∧ P x)).card
            ≤ (X.filter (fun x => (x, y.val) ∈ EB)).card :=
              card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
          _ = 3 := by rw [hcard_F_Y EB (Subset.refl _) y.val y.property]; exact hEB_degY y.val y.property
      -- Split Subcase 3a (L not injective) vs Subcase 3b (L bijective)
      by_cases hinj : Function.Injective L
      · -- Subcase 3b: L is bijective
        have hbij : Function.Bijective L := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨hinj, by simp [Fintype.card_pi, hcard_eq]⟩
        let Svec (y : Y) : X → ZMod 2 := Classical.choose (hbij.2 (Pi.single y (1 : ZMod 2)))
        have hSvec_spec : ∀ y : Y, L (Svec y) = Pi.single y 1 :=
          fun y => Classical.choose_spec (hbij.2 (Pi.single y 1))
        -- Helper: for any y, count of EB-neighbors of y with Svec y = 1 is 1 or 3
        have hSvec_cnt : ∀ y : Y,
            (Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ Svec y x = 1)).card = 1 ∨
            (Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ Svec y x = 1)).card = 3 := by
          intro y
          have h1 : L (Svec y) y = 1 := by rw [hSvec_spec y]; simp
          rw [hL_eq_card] at h1
          have hle3 : (Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ Svec y x = 1)).card ≤ 3 := by
            rw [← hcard_X_eq_filter]
            convert hdegY_le3 (fun x => ∃ hx : x ∈ X, Svec y ⟨x, hx⟩ = 1) y
          have hnot2 : ¬ 2 ∣ (Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ Svec y x = 1)).card := by
            intro hd
            have h0 : ((Finset.univ.filter (fun x : X => (x.val, y.val) ∈ EB ∧ Svec y x = 1)).card : ZMod 2) = 0 :=
              (ZMod.natCast_eq_zero_iff _ 2).mpr hd
            rw [h0] at h1
            exact zero_ne_one h1
          omega
        by_cases hhas1 : ∃ y₀ : Y,
            (Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ Svec y₀ x = 1)).card = 1
        · -- Subcase 3b(i): Some y₀ has count = 1
          obtain ⟨y₀, hy₀_cnt1⟩ := hhas1
          let s := Svec y₀
          have hs_cnt1 : (Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ s x = 1)).card = 1 :=
            hy₀_cnt1
          -- Show ∃ x_miss : X, s x_miss = 0 (since L (fun _ => 1) = fun _ => 1 ≠ Pi.single y₀ 1)
          have hmiss : ∃ xm : X, s xm = 0 := by
            by_contra hall1
            push Not at hall1
            have hs1 : ∀ x : X, s x = 1 := fun x => (zmod2_eq_zero_or_one (s x)).resolve_left (hall1 x)
            have hY_ge2 : 1 < (Finset.univ : Finset Y).card := by simp [hcard_eq]; omega
            obtain ⟨ya, _, yb, _, hab⟩ := Finset.one_lt_card.mp hY_ge2
            have hy'_ex : ∃ y' : Y, y' ≠ y₀ := by
              by_cases h : ya = y₀
              · exact ⟨yb, fun hb => hab (h.trans hb.symm)⟩
              · exact ⟨ya, h⟩
            obtain ⟨y', hy'ne⟩ := hy'_ex
            have h0 : L s y' = 0 := by rw [hSvec_spec y₀]; simp [hy'ne]
            rw [hL_eq_card] at h0
            have hcnt3 : (Finset.univ.filter (fun x : X => (x.val, y'.val) ∈ EB ∧ s x = 1)).card = 3 := by
              rw [← hcard_X_eq_filter]
              have heq : X.filter (fun x => (x, y'.val) ∈ EB ∧ ∃ hx : x ∈ X, s ⟨x, hx⟩ = 1) =
                  X.filter (fun x => (x, y'.val) ∈ EB) := by
                ext x; simp only [mem_filter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1, hs1 ⟨x, h.1⟩⟩⟩
              rw [heq, hcard_F_Y EB (Subset.refl _) y'.val y'.property]
              exact hEB_degY y'.val y'.property
            rw [hcnt3] at h0
            have h31 : ((3 : ℕ) : ZMod 2) = 1 := rfl
            rw [h31] at h0
            exact one_ne_zero h0
          obtain ⟨xm, hxm0⟩ := hmiss
          obtain ⟨xstar, hxstar_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ s x = 1)).card)
          rw [mem_filter] at hxstar_mem
          let Fflip : Fin n → Fin n → Prop := fun b a =>
            b ≠ y₀.val ∧ (a, b) ∈ EB ∧ ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1
          have hFf_adj : ∀ b a, Fflip b a → b ∈ Y ∧ a ∈ X ∧ G.Adj b a := by
            intro b a ⟨_, he, _, _⟩
            have hp := hEB_prop (a, b) he
            exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
          have hFf_degY_raw : ∀ b ∈ Y, (X.filter (Fflip b)).card = 0 ∨ (X.filter (Fflip b)).card = 2 := by
            intro b hbY
            by_cases hb0 : b = y₀.val
            · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a _; exact fun h => h.1 hb0
            · have h0 : L s ⟨b, hbY⟩ = 0 := by
                rw [hSvec_spec y₀]; simp [show (⟨b, hbY⟩ : Y) ≠ y₀ from fun h => hb0 (congrArg Subtype.val h)]
              rw [hL_eq_card] at h0
              have heq : (X.filter (Fflip b)).card =
                  (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card := by
                rw [← hcard_X_eq_filter s ⟨b, hbY⟩]
                congr 1; ext a; simp only [mem_filter, Fflip]
                exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hb0, h.2⟩⟩
              rw [heq]
              have hle3 : (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card ≤ 3 := by
                rw [← hcard_X_eq_filter s ⟨b, hbY⟩]
                convert hdegY_le3 (fun a => ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1) ⟨b, hbY⟩
              have hdvd2 : 2 ∣ (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card :=
                (ZMod.natCast_eq_zero_iff _ 2).mp h0
              omega
          have hFf_degY := fun b hb => toClassicalDeg (hFf_degY_raw b hb)
          let S : Finset X := Finset.univ.filter (fun x : X => s x = 1)
          have hS2lt : 2 * S.card < n := by
            have hsub : S ⊆ (Finset.univ : Finset X).erase xm := by
              intro x hx; rw [mem_filter] at hx
              exact mem_erase.mpr ⟨fun h => by rw [h, hxm0] at hx; exact zero_ne_one hx.2, mem_univ _⟩
            have hle : S.card ≤ X.card - 1 := by
              calc S.card ≤ ((Finset.univ : Finset X).erase xm).card := card_le_card hsub
                _ = X.card - 1 := by rw [card_erase_of_mem (mem_univ _)]; simp
            omega
          let v₀ : S := ⟨xstar, mem_filter.mpr ⟨mem_univ _, hxstar_mem.2.2⟩⟩
          have hclosed : ∀ (x : S) (w : X), (subdivGraph Y X Fflip).Adj x.val w → w ∈ S := by
            intro x w ⟨_, b, _, _, hFbw⟩
            exact mem_filter.mpr ⟨mem_univ _, by obtain ⟨_, _, hw, hs⟩ := hFbw; exact hs⟩
          have hdeg_in : ∀ x : S,
              ((subdivGraph Y X Fflip).induce (S : Set X)).degree x =
              if (x.val.val, y₀.val) ∈ EB then 2 else 3 := by
            intro x
            rw [induce_degree_eq_of_closed (subdivGraph Y X Fflip) S x (hclosed x),
                subdivGraph_degree G hno Y X Fflip hFf_adj hFf_degY x.val, filter_card_eq_classical]
            have hx1 : s x.val = 1 := (mem_filter.mp x.property).2
            have heq : Y.filter (fun b => Fflip b x.val.val) = (T x.val.val).erase y₀.val := by
              ext b
              simp only [mem_filter, mem_erase, Fflip]
              constructor
              · rintro ⟨_, hne0, he, _, _⟩
                exact ⟨hne0, ((hEB_mem _).mp he).2⟩
              · rintro ⟨hne0, hbT⟩
                have h2 := hT_sub x.val.val x.val.property hbT
                exact ⟨(mem_inter.mp h2).1, hne0, (hEB_mem _).mpr ⟨x.val.property, hbT⟩, x.val.property, hx1⟩
            rw [heq]
            by_cases hm : (x.val.val, y₀.val) ∈ EB
            · have hy0T : y₀.val ∈ T x.val.val := ((hEB_mem _).mp hm).2
              rw [if_pos hm, card_erase_of_mem hy0T, hT_card x.val.val x.val.property]
            · have hy0nT : y₀.val ∉ T x.val.val := fun h => hm ((hEB_mem _).mpr ⟨x.val.property, h⟩)
              rw [if_neg hm, erase_eq_of_notMem hy0nT, hT_card x.val.val x.val.property]
          apply subdiv_induce_false_P1 G hno hminimal Y X hdisj.symm Fflip hFf_adj hFf_degY S hS2lt v₀
          · rw [hdeg_in v₀, if_pos hxstar_mem.2.1]
          · intro v hvne
            rw [hdeg_in v]
            split_ifs with hm
            · exfalso
              have hm1 : v.val ∈ Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ s x = 1) :=
                mem_filter.mpr ⟨mem_univ _, hm, (mem_filter.mp v.property).2⟩
              have hm2 : xstar ∈ Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ s x = 1) :=
                mem_filter.mpr ⟨mem_univ _, hxstar_mem.2.1, hxstar_mem.2.2⟩
              have hle1 : (Finset.univ.filter (fun x : X => (x.val, y₀.val) ∈ EB ∧ s x = 1)).card ≤ 1 := by
                omega
              exact hvne (Subtype.ext (Finset.card_le_one.mp hle1 _ hm1 _ hm2))
            · exact le_rfl
        · -- Subcase 3b(ii): For ALL y : Y and ALL x : X with (x, y) ∈ EB, Svec y x = 1!
          push Not at hhas1
          have hSvec_all : ∀ (y : Y) (x : X), (x.val, y.val) ∈ EB → Svec y x = 1 := by
            intro y x he
            have hcnt3 : (Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB ∧ Svec y x' = 1)).card = 3 :=
              (hSvec_cnt y).resolve_left (hhas1 y)
            have hsub : Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB ∧ Svec y x' = 1) ⊆
                Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB) :=
              fun x' hx' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx').2.1⟩
            have htot3 : (Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB)).card = 3 := by
              have : (Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB)).card =
                  (X.filter (fun x' => (x', y.val) ∈ EB)).card := by
                refine Finset.card_bij (fun x' _ => x'.val) ?_ ?_ ?_
                · intro x' hx'; exact mem_filter.mpr ⟨x'.property, (mem_filter.mp hx').2⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro x' hx'; rw [mem_filter] at hx'
                  exact ⟨⟨x', hx'.1⟩, mem_filter.mpr ⟨mem_univ _, hx'.2⟩, rfl⟩
              rw [this, hcard_F_Y EB (Subset.refl _) y.val y.property]
              exact hEB_degY y.val y.property
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hmem : x ∈ Finset.univ.filter (fun x' : X => (x'.val, y.val) ∈ EB ∧ Svec y x' = 1) :=
              heq ▸ mem_filter.mpr ⟨mem_univ _, he⟩
            exact (mem_filter.mp hmem).2.2
          -- Pick x₀ ∈ X and two distinct EB-neighbors y₁, y₂ ∈ Y
          let x₀ : X := ⟨hXne.choose, hXne.choose_spec⟩
          have hTx0_gt1 : 1 < (T x₀.val).card := by rw [hT_card x₀.val x₀.property]; omega
          obtain ⟨y₁v, hy₁T, y₂v, hy₂T, hy12_ne⟩ := Finset.one_lt_card.mp hTx0_gt1
          let y₁ : Y := ⟨y₁v, (mem_inter.mp (hT_sub x₀.val x₀.property hy₁T)).1⟩
          let y₂ : Y := ⟨y₂v, (mem_inter.mp (hT_sub x₀.val x₀.property hy₂T)).1⟩
          have hy12 : y₁ ≠ y₂ := fun h => hy12_ne (congrArg Subtype.val h)
          have he01 : (x₀.val, y₁.val) ∈ EB := (hEB_mem _).mpr ⟨x₀.property, hy₁T⟩
          have he02 : (x₀.val, y₂.val) ∈ EB := (hEB_mem _).mpr ⟨x₀.property, hy₂T⟩
          let s : X → ZMod 2 := Svec y₁ + Svec y₂
          have hLs : L s = Pi.single y₁ 1 + Pi.single y₂ 1 := by
            rw [map_add, hSvec_spec y₁, hSvec_spec y₂]
          have hs_x0 : s x₀ = 0 := by
            simp only [s, Pi.add_apply, hSvec_all y₁ x₀ he01, hSvec_all y₂ x₀ he02]
            rfl
          -- For y₁ and y₂, exact count of EB-neighbors with s = 1 is 1!
          have hcnt_y1 : (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card = 1 := by
            have h1 : L s y₁ = 1 := by rw [hLs]; simp [hy12]
            rw [hL_eq_card] at h1
            have hsub : Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1) ⊆
                (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB)).erase x₀ := by
              intro x hx; rw [mem_filter] at hx
              refine mem_erase.mpr ⟨fun h => by rw [h, hs_x0] at hx; exact zero_ne_one hx.2.2,
                mem_filter.mpr ⟨mem_univ _, hx.2.1⟩⟩
            have htot3 : (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB)).card = 3 := by
              have : (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB)).card =
                  (X.filter (fun x => (x, y₁.val) ∈ EB)).card := by
                refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                · intro x hx; exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro x hx; rw [mem_filter] at hx; exact ⟨⟨x, hx.1⟩, mem_filter.mpr ⟨mem_univ _, hx.2⟩, rfl⟩
              rw [this, hcard_F_Y EB (Subset.refl _) y₁.val y₁.property]; exact hEB_degY y₁.val y₁.property
            have hle2 : (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card ≤ 2 := by
              have hmem0 : x₀ ∈ Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB) :=
                mem_filter.mpr ⟨mem_univ _, he01⟩
              have := card_le_card hsub
              rw [card_erase_of_mem hmem0, htot3] at this
              omega
            have hnot2 : ¬ 2 ∣ (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card := by
              intro hd
              have h0 : ((Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card : ZMod 2) = 0 :=
                (ZMod.natCast_eq_zero_iff _ 2).mpr hd
              rw [h0] at h1; exact zero_ne_one h1
            omega
          have hcnt_y2 : (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card = 1 := by
            have h1 : L s y₂ = 1 := by rw [hLs]; simp [hy12.symm]
            rw [hL_eq_card] at h1
            have hsub : Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1) ⊆
                (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB)).erase x₀ := by
              intro x hx; rw [mem_filter] at hx
              refine mem_erase.mpr ⟨fun h => by rw [h, hs_x0] at hx; exact zero_ne_one hx.2.2,
                mem_filter.mpr ⟨mem_univ _, hx.2.1⟩⟩
            have htot3 : (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB)).card = 3 := by
              have : (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB)).card =
                  (X.filter (fun x => (x, y₂.val) ∈ EB)).card := by
                refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                · intro x hx; exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro x hx; rw [mem_filter] at hx; exact ⟨⟨x, hx.1⟩, mem_filter.mpr ⟨mem_univ _, hx.2⟩, rfl⟩
              rw [this, hcard_F_Y EB (Subset.refl _) y₂.val y₂.property]; exact hEB_degY y₂.val y₂.property
            have hle2 : (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card ≤ 2 := by
              have hmem0 : x₀ ∈ Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB) :=
                mem_filter.mpr ⟨mem_univ _, he02⟩
              have := card_le_card hsub
              rw [card_erase_of_mem hmem0, htot3] at this
              omega
            have hnot2 : ¬ 2 ∣ (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card := by
              intro hd
              have h0 : ((Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card : ZMod 2) = 0 :=
                (ZMod.natCast_eq_zero_iff _ 2).mpr hd
              rw [h0] at h1; exact zero_ne_one h1
            omega
          obtain ⟨u₁, hu₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card)
          obtain ⟨u₂, hu₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card)
          rw [mem_filter] at hu₁_mem hu₂_mem
          have hu1_ne_x0 : u₁ ≠ x₀ := fun h => by rw [h, hs_x0] at hu₁_mem; exact zero_ne_one hu₁_mem.2.2
          have hu2_ne_x0 : u₂ ≠ x₀ := fun h => by rw [h, hs_x0] at hu₂_mem; exact zero_ne_one hu₂_mem.2.2
          have hu12_ne : u₁ ≠ u₂ := by
            intro heq; subst heq
            exact no_c4 G hno (fun h => hu1_ne_x0 (Subtype.ext h.symm)) hy12_ne
              (hEB_prop _ he01).2.2 (hEB_prop _ hu₁_mem.2.1).2.2.symm
              (hEB_prop _ hu₂_mem.2.1).2.2 (hEB_prop _ he02).2.2.symm
          -- Unique characterization of u₁, u₂
          have hu1_uniq : ∀ x : X, (x.val, y₁.val) ∈ EB → s x = 1 → x = u₁ := by
            intro x he hs1
            have hle1 : (Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1)).card ≤ 1 := by omega
            have hm1 : x ∈ Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1) :=
              mem_filter.mpr ⟨mem_univ _, he, hs1⟩
            have hm2 : u₁ ∈ Finset.univ.filter (fun x : X => (x.val, y₁.val) ∈ EB ∧ s x = 1) :=
              mem_filter.mpr ⟨mem_univ _, hu₁_mem.2.1, hu₁_mem.2.2⟩
            exact Finset.card_le_one.mp hle1 _ hm1 _ hm2
          have hu2_uniq : ∀ x : X, (x.val, y₂.val) ∈ EB → s x = 1 → x = u₂ := by
            intro x he hs1
            have hle1 : (Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1)).card ≤ 1 := by omega
            have hm1 : x ∈ Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1) :=
              mem_filter.mpr ⟨mem_univ _, he, hs1⟩
            have hm2 : u₂ ∈ Finset.univ.filter (fun x : X => (x.val, y₂.val) ∈ EB ∧ s x = 1) :=
              mem_filter.mpr ⟨mem_univ _, hu₂_mem.2.1, hu₂_mem.2.2⟩
            exact Finset.card_le_one.mp hle1 _ hm1 _ hm2
          -- Show ∃ xm : X, xm ≠ x₀ ∧ s xm = 0 (so |V_plus| ≤ m - 1!)
          have hmiss : ∃ xm : X, xm ≠ x₀ ∧ s xm = 0 := by
            by_contra hall1
            push Not at hall1
            have hs1 : ∀ x : X, x ≠ x₀ → s x = 1 :=
              fun x hne => (zmod2_eq_zero_or_one (s x)).resolve_left (hall1 x hne)
            -- Pick y₃ ∈ Y \ T x₀ (exists since Y.card = X.card ≥ 7 > 3 = (T x₀).card!)
            have hdiff_pos : 0 < (Y \ T x₀.val).card := by
              have hle : (Y ∩ T x₀.val).card ≤ (T x₀.val).card := card_le_card inter_subset_right
              have hsd := Finset.card_sdiff_add_card_inter Y (T x₀.val)
              rw [hT_card x₀.val x₀.property] at hle
              omega
            obtain ⟨y₃v, hy₃⟩ := Finset.card_pos.mp hdiff_pos
            rw [mem_sdiff] at hy₃
            let y₃ : Y := ⟨y₃v, hy₃.1⟩
            have hy3_ne1 : y₃ ≠ y₁ := fun h => hy₃.2 (by have hv : y₃v = y₁v := congrArg Subtype.val h; rwa [hv])
            have hy3_ne2 : y₃ ≠ y₂ := fun h => hy₃.2 (by have hv : y₃v = y₂v := congrArg Subtype.val h; rwa [hv])
            have h0 : L s y₃ = 0 := by rw [hLs]; simp [hy3_ne1, hy3_ne2]
            rw [hL_eq_card, ← hcard_X_eq_filter] at h0
            have heq : X.filter (fun x => (x, y₃.val) ∈ EB ∧ ∃ hx : x ∈ X, s ⟨x, hx⟩ = 1) =
                X.filter (fun x => (x, y₃.val) ∈ EB) := by
              ext x; simp only [mem_filter]
              refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hxX, he⟩ => ⟨hxX, he, hxX, hs1 ⟨x, hxX⟩ ?_⟩⟩
              intro hxeq
              have : x = x₀.val := congrArg Subtype.val hxeq
              exact hy₃.2 (((hEB_mem _).mp (this ▸ he)).2)
            rw [heq, hcard_F_Y EB (Subset.refl _) y₃.val y₃.property, hEB_degY y₃.val y₃.property] at h0
            have h31 : ((3 : ℕ) : ZMod 2) = 1 := rfl
            rw [h31] at h0
            exact one_ne_zero h0
          obtain ⟨xm, hxm_ne, hxm0⟩ := hmiss
          -- Build M^+(S) on V_plus = insert x₀ {x : s x = 1}!
          let Fflip : Fin n → Fin n → Prop := fun b a =>
            (a, b) ∈ EB ∧
            ((b ≠ y₁.val ∧ b ≠ y₂.val ∧ ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1) ∨
             (b = y₁.val ∧ (a = u₁.val ∨ a = x₀.val)) ∨
             (b = y₂.val ∧ (a = u₂.val ∨ a = x₀.val)))
          have hFf_adj : ∀ b a, Fflip b a → b ∈ Y ∧ a ∈ X ∧ G.Adj b a := by
            intro b a ⟨he, _⟩
            have hp := hEB_prop (a, b) he
            exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
          have hFf_degY_raw : ∀ b ∈ Y, (X.filter (Fflip b)).card = 0 ∨ (X.filter (Fflip b)).card = 2 := by
            intro b hbY
            by_cases hb1 : b = y₁.val
            · right; subst hb1
              have heq : X.filter (Fflip y₁.val) = {u₁.val, x₀.val} := by
                ext a; simp only [mem_filter, mem_insert, mem_singleton, Fflip]
                constructor
                · rintro ⟨_, _, h1 | h2 | h3⟩
                  · exact absurd rfl h1.1
                  · exact h2.2
                  · exact absurd h3.1 hy12_ne
                · rintro (rfl | rfl)
                  · exact ⟨u₁.property, hu₁_mem.2.1, Or.inr (Or.inl ⟨trivial, Or.inl rfl⟩)⟩
                  · exact ⟨x₀.property, he01, Or.inr (Or.inl ⟨trivial, Or.inr rfl⟩)⟩
              rw [heq, card_pair (fun h => hu1_ne_x0 (Subtype.ext h))]
            · by_cases hb2 : b = y₂.val
              · right; subst hb2
                have heq : X.filter (Fflip y₂.val) = {u₂.val, x₀.val} := by
                  ext a; simp only [mem_filter, mem_insert, mem_singleton, Fflip]
                  constructor
                  · rintro ⟨_, _, h1 | h2 | h3⟩
                    · exact absurd rfl h1.2.1
                    · exact absurd h2.1 hy12_ne.symm
                    · exact h3.2
                  · rintro (rfl | rfl)
                    · exact ⟨u₂.property, hu₂_mem.2.1, Or.inr (Or.inr ⟨trivial, Or.inl rfl⟩)⟩
                    · exact ⟨x₀.property, he02, Or.inr (Or.inr ⟨trivial, Or.inr rfl⟩)⟩
                rw [heq, card_pair (fun h => hu2_ne_x0 (Subtype.ext h))]
              · have h0 : L s ⟨b, hbY⟩ = 0 := by
                  rw [hLs]; simp [
                    show (⟨b, hbY⟩ : Y) ≠ y₁ from fun h => hb1 (congrArg Subtype.val h),
                    show (⟨b, hbY⟩ : Y) ≠ y₂ from fun h => hb2 (congrArg Subtype.val h)]
                rw [hL_eq_card] at h0
                have heq : (X.filter (Fflip b)).card =
                    (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card := by
                  rw [← hcard_X_eq_filter s ⟨b, hbY⟩]
                  congr 1; ext a; simp only [mem_filter, Fflip]
                  constructor
                  · rintro ⟨haX, he, h1 | h2 | h3⟩
                    · exact ⟨haX, he, h1.2.2⟩
                    · exact absurd h2.1 hb1
                    · exact absurd h3.1 hb2
                  · rintro ⟨haX, he, h⟩
                    exact ⟨haX, he, Or.inl ⟨hb1, hb2, h⟩⟩
                rw [heq]
                have hle3 : (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card ≤ 3 := by
                  rw [← hcard_X_eq_filter s ⟨b, hbY⟩]
                  convert hdegY_le3 (fun a => ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1) ⟨b, hbY⟩
                have hdvd2 : 2 ∣ (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card :=
                  (ZMod.natCast_eq_zero_iff _ 2).mp h0
                omega
          have hFf_degY := fun b hb => toClassicalDeg (hFf_degY_raw b hb)
          let Vplus : Finset X := insert x₀ (Finset.univ.filter (fun x : X => s x = 1))
          have hVp2lt : 2 * Vplus.card < n := by
            have hsub : Vplus ⊆ (Finset.univ : Finset X).erase xm := by
              intro x hx
              simp only [Vplus, mem_insert, mem_filter, mem_univ, true_and] at hx
              refine mem_erase.mpr ⟨?_, mem_univ _⟩
              intro hxeq; subst hxeq
              rcases hx with h1 | h2
              · exact hxm_ne h1
              · rw [hxm0] at h2; exact zero_ne_one h2
            have hle : Vplus.card ≤ X.card - 1 := by
              calc Vplus.card ≤ ((Finset.univ : Finset X).erase xm).card := card_le_card hsub
                _ = X.card - 1 := by rw [card_erase_of_mem (mem_univ _)]; simp
            omega
          have hclosed : ∀ (x : Vplus) (w : X), (subdivGraph Y X Fflip).Adj x.val w → w ∈ Vplus := by
            intro x w ⟨_, b, _, _, _, hcase⟩
            simp only [Vplus, mem_insert, mem_filter, mem_univ, true_and]
            rcases hcase with ⟨_, _, _, hs⟩ | ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩
            · exact Or.inr hs
            · exact Or.inr ((Subtype.ext h1 : w = u₁) ▸ hu₁_mem.2.2)
            · exact Or.inl (Subtype.ext h2)
            · exact Or.inr ((Subtype.ext h1 : w = u₂) ▸ hu₂_mem.2.2)
            · exact Or.inl (Subtype.ext h2)
          let v₀ : Vplus := ⟨x₀, mem_insert_self _ _⟩
          apply subdiv_induce_false_P1 G hno hminimal Y X hdisj.symm Fflip hFf_adj hFf_degY Vplus hVp2lt v₀
          · rw [induce_degree_eq_of_closed (subdivGraph Y X Fflip) Vplus v₀ (hclosed v₀),
                subdivGraph_degree G hno Y X Fflip hFf_adj hFf_degY x₀, filter_card_eq_classical]
            have heq : Y.filter (fun b => Fflip b x₀.val) = {y₁.val, y₂.val} := by
              ext b; simp only [mem_filter, mem_insert, mem_singleton, Fflip]
              constructor
              · rintro ⟨_, _, h1 | h2 | h3⟩
                · obtain ⟨_, _, _, hs1⟩ := h1
                  rw [hs_x0] at hs1; exact absurd hs1 zero_ne_one
                · exact Or.inl h2.1
                · exact Or.inr h3.1
              · rintro (rfl | rfl)
                · exact ⟨y₁.property, he01, Or.inr (Or.inl ⟨rfl, Or.inr trivial⟩)⟩
                · exact ⟨y₂.property, he02, Or.inr (Or.inr ⟨rfl, Or.inr trivial⟩)⟩
            rw [heq, card_pair hy12_ne]
          · intro v hvne
            have hv_ne_x0 : v.val ≠ x₀ := fun h => hvne (Subtype.ext h)
            have hv_s1 : s v.val = 1 := by
              have hm := v.property
              simp only [Vplus, mem_insert, mem_filter, mem_univ, true_and] at hm
              exact hm.resolve_left hv_ne_x0
            rw [induce_degree_eq_of_closed (subdivGraph Y X Fflip) Vplus v (hclosed v),
                subdivGraph_degree G hno Y X Fflip hFf_adj hFf_degY v.val, filter_card_eq_classical]
            have heq : Y.filter (fun b => Fflip b v.val.val) = T v.val.val := by
              ext b; simp only [mem_filter, Fflip]
              constructor
              · rintro ⟨_, he, _⟩; exact ((hEB_mem _).mp he).2
              · intro hbT
                have he : (v.val.val, b) ∈ EB := (hEB_mem _).mpr ⟨v.val.property, hbT⟩
                have hbY : b ∈ Y := (hEB_prop _ he).2.1
                refine ⟨hbY, he, ?_⟩
                by_cases hb1 : b = y₁.val
                · subst hb1
                  have hvu1 : v.val = u₁ := hu1_uniq v.val he hv_s1
                  exact Or.inr (Or.inl ⟨rfl, Or.inl (congrArg Subtype.val hvu1)⟩)
                · by_cases hb2 : b = y₂.val
                  · subst hb2
                    have hvu2 : v.val = u₂ := hu2_uniq v.val he hv_s1
                    exact Or.inr (Or.inr ⟨rfl, Or.inl (congrArg Subtype.val hvu2)⟩)
                  · exact Or.inl ⟨hb1, hb2, v.val.property, hv_s1⟩
            rw [heq, hT_card v.val.val v.val.property]
      · -- Subcase 3a: L is NOT injective -> non-zero kernel vector s
        have hker : ∃ s : X → ZMod 2, s ≠ 0 ∧ L s = 0 := by
          unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨s₁, s₂, hLeq, hne⟩ := hinj
          refine ⟨s₁ - s₂, sub_ne_zero.mpr hne, ?_⟩
          rw [map_sub, hLeq, sub_self]
        obtain ⟨s, hs_ne, hLs0⟩ := hker
        let Fflip : Fin n → Fin n → Prop := fun b a =>
          (a, b) ∈ EB ∧ ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1
        have hFf_adj : ∀ b a, Fflip b a → b ∈ Y ∧ a ∈ X ∧ G.Adj b a := by
          intro b a ⟨he, _, _⟩
          have hp := hEB_prop (a, b) he
          exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
        have hFf_degY_raw : ∀ b ∈ Y, (X.filter (Fflip b)).card = 0 ∨ (X.filter (Fflip b)).card = 2 := by
          intro b hbY
          have h0 : L s ⟨b, hbY⟩ = 0 := congrFun hLs0 ⟨b, hbY⟩
          rw [hL_eq_card] at h0
          have heq : (X.filter (Fflip b)).card =
              (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card :=
            hcard_X_eq_filter s ⟨b, hbY⟩
          rw [heq]
          have hle3 : (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card ≤ 3 := by
            rw [← hcard_X_eq_filter s ⟨b, hbY⟩]
            convert hdegY_le3 (fun a => ∃ ha : a ∈ X, s ⟨a, ha⟩ = 1) ⟨b, hbY⟩
          have hdvd2 : 2 ∣ (Finset.univ.filter (fun x : X => (x.val, b) ∈ EB ∧ s x = 1)).card :=
            (ZMod.natCast_eq_zero_iff _ 2).mp h0
          omega
        have hFf_degY := fun b hb => toClassicalDeg (hFf_degY_raw b hb)
        let S : Finset X := Finset.univ.filter (fun x : X => s x = 1)
        have hSne : S.Nonempty := by
          obtain ⟨x, hx⟩ := Function.ne_iff.mp hs_ne
          exact ⟨x, mem_filter.mpr ⟨mem_univ _, (zmod2_eq_zero_or_one (s x)).resolve_left hx⟩⟩
        have hSlt : S.card < n := by
          have h1 : S.card ≤ X.card := by
            calc S.card ≤ (Finset.univ : Finset X).card := card_le_card (subset_univ S)
              _ = X.card := by simp
          have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
          omega
        apply subdiv_induce_false_minDeg3 G hno hminimal Y X hdisj.symm Fflip hFf_adj hFf_degY S hSne hSlt
        intro x
        rw [induce_degree_eq_of_closed (subdivGraph Y X Fflip) S x]
        · rw [subdivGraph_degree G hno Y X Fflip hFf_adj hFf_degY x.val, filter_card_eq_classical]
          have hx1 : s x.val = 1 := (mem_filter.mp x.property).2
          have heq : Y.filter (fun b => Fflip b x.val.val) = T x.val.val := by
            ext b; simp only [mem_filter, Fflip]
            constructor
            · rintro ⟨_, he, _⟩; exact ((hEB_mem _).mp he).2
            · intro hbT
              have he : (x.val.val, b) ∈ EB := (hEB_mem _).mpr ⟨x.val.property, hbT⟩
              exact ⟨(hEB_prop _ he).2.1, he, x.val.property, hx1⟩
          rw [heq, hT_card x.val.val x.val.property]
        · intro w ⟨_, b, _, _, _, _, hs1⟩
          exact mem_filter.mpr ⟨mem_univ _, hs1⟩

/-- **COROLLARY 1 (STRICT HALL EXPANSION OF ALL INDEPENDENT SETS):**
In every minimum-order counterexample `G` to `Erdos64.erdos_64`, every nonempty
independent set `X` satisfies `|N_G(X)| ≥ |X| + 1`. -/
theorem strict_hall_expansion {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (X : Finset (Fin n)) (hXne : X.Nonempty) (hXind : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) :
    X.card < (X.biUnion (fun x => G.neighborFinset x)).card := by
  by_contra hle
  push Not at hle
  let Y := X.biUnion (fun x => G.neighborFinset x)
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a haX haY
    rw [mem_biUnion] at haY
    obtain ⟨x, hxX, hax⟩ := haY
    exact hXind x hxX a haX ((G.mem_neighborFinset x a).mp hax)
  have hdeg3 : ∀ x ∈ X, 3 ≤ (Y ∩ G.neighborFinset x).card := by
    intro x hx
    have hsub : G.neighborFinset x ⊆ Y ∩ G.neighborFinset x :=
      Finset.subset_inter (Finset.subset_biUnion_of_mem (fun v => G.neighborFinset v) hx) (Subset.refl _)
    calc 3 ≤ G.minDegree := hmin
      _ ≤ G.degree x := G.minDegree_le_degree x
      _ = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
      _ ≤ (Y ∩ G.neighborFinset x).card := card_le_card hsub
  exact bipartite_one_sided_strict_halving G hno hminimal X Y hdisj hXne hle hdeg3

/-- **COROLLARY 2 (`α(G) < n / 2`):** Every independent set in a min-order counterexample has `2 * |X| < n`. -/
theorem indep_card_lt_half {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (X : Finset (Fin n)) (hXind : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) :
    2 * X.card < n := by
  by_cases hXne : X.Nonempty
  · have hhall := strict_hall_expansion G hmin hno hminimal X hXne hXind
    have hdisj : Disjoint X (X.biUnion (fun x => G.neighborFinset x)) := by
      rw [Finset.disjoint_left]
      intro a haX haY
      rw [mem_biUnion] at haY
      obtain ⟨x, hxX, hax⟩ := haY
      exact hXind x hxX a haX ((G.mem_neighborFinset x a).mp hax)
    have hle : X.card + (X.biUnion (fun x => G.neighborFinset x)).card ≤ n := by
      have := Finset.card_le_univ (X ∪ X.biUnion (fun x => G.neighborFinset x))
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
      exact this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne, card_empty]
    have hne : Nonempty (Fin n) := by
      by_contra hempty
      have : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
      have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
      omega
    have hpos : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr hne
    rw [Fintype.card_fin] at hpos
    omega

/-- **COROLLARY 3 (`NON-BIPARTITE`):** No minimum-order counterexample is bipartite! -/
theorem not_bipartite {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H) :
    ¬ ∃ c : Fin n → Bool, ∀ a b, G.Adj a b → c a ≠ c b := by
  rintro ⟨c, hc⟩
  let X0 : Finset (Fin n) := Finset.univ.filter (fun v => c v = false)
  let X1 : Finset (Fin n) := Finset.univ.filter (fun v => c v = true)
  have h0 : 2 * X0.card < n := indep_card_lt_half G hmin hno hminimal X0 (fun a ha b hb hadj => by
    rw [mem_filter] at ha hb; exact hc a b hadj (ha.2.trans hb.2.symm))
  have h1 : 2 * X1.card < n := indep_card_lt_half G hmin hno hminimal X1 (fun a ha b hb hadj => by
    rw [mem_filter] at ha hb; exact hc a b hadj (ha.2.trans hb.2.symm))
  have hsum : X0.card + X1.card = n := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : X0 ∪ X1 = Finset.univ := by
        ext v; simp only [X0, X1, mem_union, mem_filter, mem_univ, true_and]; cases c v <;> simp
      rw [hu, card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro v hv0 hv1; rw [mem_filter] at hv0 hv1
      rw [hv0.2] at hv1; exact Bool.false_ne_true hv1.2
  omega

end E64StrictHall
end

section
open SimpleGraph Finset
open scoped Classical

namespace E64QuotientPaths

open SimpleGraph Finset
open scoped Classical

private def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

private lemma hasPow2Cycle_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : HasPow2Cycle G) : HasPow2Cycle H := by
  obtain ⟨k, v, c, hk, hc, hlen⟩ := h
  exact ⟨k, e v, c.map e.toHom, hk, hc.map e.injective, by simpa using hlen⟩

private lemma pow2_ge_four {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

private lemma pow2_succ_ge_eight {k : ℕ} (hk : 2 ≤ k) : 8 ≤ 2 ^ (k + 1) := by
  have := pow2_ge_four hk
  rw [pow_succ]; omega

private lemma pow2_succ2_ge_sixteen {k : ℕ} (hk : 2 ≤ k) : 16 ≤ 2 ^ (k + 2) := by
  have := pow2_succ_ge_eight hk
  rw [pow_succ]; omega

private lemma fin_val_one_of_gt {m : ℕ} [NeZero m] (hm : 1 < m) : (1 : Fin m).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt hm]

private lemma fin_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (r : Fin m) : r ≠ r + 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, fin_val_one_of_gt (by omega)] at hv
  by_cases hlt : r.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hlast : r.val = m - 1 := by omega
    rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega

private lemma fin_add_one_ne_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (r : Fin m) :
    r + 1 ≠ r - 1 := by
  intro h
  have h1 : (r + 1) - (r - 1) = (2 : Fin m) := by
    have ha : (r + 1) - (r - 1) = (1 : Fin m) + 1 := by abel
    have hb : (1 : Fin m) + 1 = (2 : Fin m) := by
      apply Fin.ext
      rw [Fin.val_add, fin_val_one_of_gt (by omega)]
      change (1 + 1) % m = 2 % m
      rfl
    exact ha.trans hb
  rw [h, sub_self] at h1
  have hv := congrArg Fin.val h1.symm
  have h2 : (2 : Fin m).val = 2 := by
    change 2 % m = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2] at hv
  simp at hv

private lemma fin3_third_ne (a b : Fin 3) (h : a ≠ b) : a ≠ -(a + b) ∧ -(a + b) ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

private lemma fin3_add_one_ne_sub_one (a : Fin 3) : a + 1 ≠ a - 1 := by
  fin_cases a <;> decide

private lemma fin3_ne_cases (a c : Fin 3) (h : c ≠ a) : c = a + 1 ∨ c = a - 1 := by
  fin_cases a <;> fin_cases c <;> first | exact absurd rfl h | decide

private lemma fin5_add_one_ne_sub_one (a : Fin 5) : a + 1 ≠ a - 1 := by
  fin_cases a <;> decide

private lemma pentagon_steps_eq (f : ℕ) (h1 : 1 ≤ f) (h4 : f ≤ 4) (p : Bool) :
    (if (if p then decide (3 ≤ f) else decide (f ≤ 2)) then f else 5 - f) + 1 =
    if decide (f = 1 ∨ f = 4) then (if p then 5 else 2) else (if p then 4 else 3) := by
  cases p <;> interval_cases f <;> decide

private lemma no_c4 {n : ℕ} (G : SimpleGraph (Fin n)) (hno : ¬ HasPow2Cycle G)
    {a b c d : Fin n} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simp only [w, Walk.tail_cons]
      simp [Walk.isPath_def, hbc.ne, hcd.ne, hda.ne, hab.ne.symm, hbd, hac.symm]
    · change 3 ≤ 4; decide
  exact hno ⟨2, a, w, le_rfl, hcyc, rfl⟩

/- 1. Helper: build a simple cycle from a nodup adjacent list & concatenate block rings -/

private lemma walkOfChain_exists {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (u : V), (u :: l).IsChain G.Adj →
      ∃ (p : G.Walk u ((u :: l).getLast (List.cons_ne_nil u l))),
        p.support = u :: l ∧ p.length = l.length
  | [], u, _ => ⟨Walk.nil, rfl, rfl⟩
  | v :: l, u, h => by
    have huv : G.Adj u v := (List.isChain_cons_cons.mp h).1
    have hrest : (v :: l).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
    obtain ⟨p, hps, hpl⟩ := walkOfChain_exists l v hrest
    have hgl : (v :: l).getLast (List.cons_ne_nil v l) =
        (u :: v :: l).getLast (List.cons_ne_nil u (v :: l)) :=
      (List.getLast_cons (List.cons_ne_nil v l)).symm
    refine ⟨Walk.cons huv (p.copy rfl hgl), ?_, ?_⟩
    · simp [Walk.support_cons, hps]
    · simp [Walk.length_cons, hpl]

private lemma cycle_of_nodup_chain {V : Type*} (G : SimpleGraph V) (u : V) (l : List V)
    (hlen : 2 ≤ l.length) (hnodup : (u :: l).Nodup) (hchain : (u :: l).IsChain G.Adj)
    (hclose : G.Adj ((u :: l).getLast (List.cons_ne_nil u l)) u) :
    ∃ (c : G.Walk u u), c.IsCycle ∧ c.length = l.length + 1 := by
  obtain ⟨p, hp_supp, hp_len⟩ := walkOfChain_exists l u hchain
  have hp_path : p.IsPath := by rw [Walk.isPath_def, hp_supp]; exact hnodup
  let c : G.Walk u u := Walk.cons hclose.symm p.reverse
  refine ⟨c, ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_tail_of_not_nil c Walk.not_nil_cons]
      simp only [c, Walk.support_cons, List.tail_cons]
      exact hp_path.reverse.support_nodup
    · simp only [c, Walk.length_cons, Walk.length_reverse, hp_len]
      omega
  · simp only [c, Walk.length_cons, Walk.length_reverse, hp_len]

private lemma chain_of_getElem {V : Type*} {R : V → V → Prop} :
    ∀ (l : List V),
      (∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi)) →
      l.IsChain R
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h 0 (by simp), chain_of_getElem (b :: t) fun i hi => ?_⟩
    have hi' : i + 1 + 1 < (a :: b :: t).length := by simp at hi ⊢; omega
    have hstep := h (i + 1) hi'
    simpa only [List.getElem_cons_succ] using hstep

private lemma cycle_of_block_ring {V : Type*} (G : SimpleGraph V) {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (block : Fin L → List V)
    (hne : ∀ r, block r ≠ [])
    (hchain : ∀ r, (block r).IsChain G.Adj)
    (hnodup : ∀ r, (block r).Nodup)
    (hdisj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x ∈ block r₁, x ∉ block r₂)
    (hcross : ∀ r : Fin L, G.Adj ((block r).getLast (hne r)) ((block (r + 1)).head (hne (r + 1)))) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = ∑ r : Fin L, (block r).length := by
  let fullList : List V := ((List.finRange L).map block).flatten
  have hfull_len : fullList.length = ∑ r : Fin L, (block r).length := by
    simp only [fullList, List.length_flatten, List.map_map]
    rw [← Fin.sum_univ_def]
    rfl
  have hfull_nodup : fullList.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl; rw [List.mem_map] at hl; obtain ⟨r, _, rfl⟩ := hl; exact hnodup r
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange L)
      intro r₁ r₂ _ _ hne_r
      exact List.disjoint_left.mpr (hdisj r₁ r₂ hne_r)
  have hconcat_chain : ∀ (m : ℕ) (hm : m ≤ L),
      (((List.finRange L).take m).map block).flatten.IsChain G.Adj := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have htake : (List.finRange L).take (m + 1) = (List.finRange L).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      cases m with
      | zero => simpa using hchain ⟨0, by omega⟩
      | succ m' =>
        have hprev_ne : (((List.finRange L).take (m' + 1)).map block).flatten ≠ [] := by
          intro hemp
          have htake' : (List.finRange L).take (m' + 1) = (List.finRange L).take m' ++ [⟨m', by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htake', List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hemp
          exact hne ⟨m', by omega⟩ (List.append_eq_nil_iff.mp hemp).2
        have hprev_last : ((((List.finRange L).take (m' + 1)).map block).flatten).getLast hprev_ne =
            (block ⟨m', by omega⟩).getLast (hne ⟨m', by omega⟩) := by
          have htake' : (List.finRange L).take (m' + 1) = (List.finRange L).take m' ++ [⟨m', by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          simp only [htake', List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
          exact List.getLast_append_of_ne_nil _ (hne ⟨m', by omega⟩)
        rw [List.isChain_append]
        refine ⟨ih (by omega), hchain ⟨m' + 1, by omega⟩, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast hprev_ne, Option.mem_some_iff] at hx
        rw [List.head?_eq_some_head (hne ⟨m' + 1, by omega⟩), Option.mem_some_iff] at hy
        subst hx hy
        rw [hprev_last]
        have hsucc : (⟨m', by omega⟩ : Fin L) + 1 = ⟨m' + 1, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_add, fin_val_one_of_gt (by omega)]
          exact Nat.mod_eq_of_lt (by change m' + 1 < L; omega)
        simpa only [hsucc] using hcross ⟨m', by omega⟩
  have hfull_chain : fullList.IsChain G.Adj := by
    have := hconcat_chain L le_rfl
    rwa [List.take_of_length_le (by simp)] at this
  have hlen_ge3 : 3 ≤ fullList.length := by
    rw [hfull_len]
    have hge1 : ∀ r : Fin L, 1 ≤ (block r).length := fun r => List.length_pos_iff.mpr (hne r)
    calc 3 ≤ L := hL
      _ = ∑ _r : Fin L, 1 := by simp
      _ ≤ ∑ r : Fin L, (block r).length := Finset.sum_le_sum fun r _ => hge1 r
  have hfull_ne : fullList ≠ [] := fun h => by rw [h] at hlen_ge3; simp at hlen_ge3
  have hfull_head : fullList.head hfull_ne = (block ⟨0, by omega⟩).head (hne ⟨0, by omega⟩) := by
    have hfr_ne : List.finRange L ≠ [] := fun h => by
      have := congrArg List.length h; simp at this; omega
    have hsplit : List.finRange L = ⟨0, by omega⟩ :: (List.finRange L).tail := by
      have hhead : (List.finRange L).head hfr_ne = ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem]; simp
      conv_lhs => rw [← List.cons_head_tail hfr_ne, hhead]
    have heq : fullList = block ⟨0, by omega⟩ ++ ((List.finRange L).tail.map block).flatten := by
      dsimp only [fullList]
      conv_lhs => rw [hsplit]
      rw [List.map_cons, List.flatten_cons]
    simp only [heq, List.head_append_of_ne_nil (hne ⟨0, by omega⟩)]
  have hfull_last : fullList.getLast hfull_ne = (block ⟨L - 1, by omega⟩).getLast (hne ⟨L - 1, by omega⟩) := by
    have htake : List.finRange L = (List.finRange L).take (L - 1) ++ [⟨L - 1, by omega⟩] := by
      have h1 := List.take_succ_eq_append_getElem (l := List.finRange L) (i := L - 1) (by simp; omega)
      rw [show L - 1 + 1 = L by omega, List.take_of_length_le (by simp)] at h1
      simpa using h1
    have heq : fullList = (((List.finRange L).take (L - 1)).map block).flatten ++ block ⟨L - 1, by omega⟩ := by
      dsimp only [fullList]
      conv_lhs => rw [htake]
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    simp only [heq, List.getLast_append_of_ne_nil _ (hne ⟨L - 1, by omega⟩)]
  have hclose : G.Adj (fullList.getLast hfull_ne) (fullList.head hfull_ne) := by
    rw [hfull_last, hfull_head]
    have hwrap : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add, fin_val_one_of_gt (by omega), show L - 1 + 1 = L by omega, Nat.mod_self]
    simpa only [hwrap] using hcross ⟨L - 1, by omega⟩
  cases hfl : fullList with
  | nil => exact absurd hfl hfull_ne
  | cons u rest =>
    have hrest_len : rest.length + 1 = fullList.length := by rw [hfl]; simp
    have hclose' : G.Adj ((u :: rest).getLast (List.cons_ne_nil u rest)) u := by
      simpa only [hfl, List.head_cons] using hclose
    obtain ⟨cyc, hcyc, hcyclen⟩ := cycle_of_nodup_chain G u rest (by omega)
      (hfl ▸ hfull_nodup) (hfl ▸ hfull_chain) hclose'
    exact ⟨u, cyc, hcyc, by rw [hcyclen, hrest_len, hfull_len]⟩

/- 2. Vertex Identification Core (`G_{u=v}`): Powers-of-2 Distance Paths & Non-Triangle Edge Cycles -/

private def identifyGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph {x : Fin n // x ≠ v} where
  Adj a b := a ≠ b ∧
    (G.Adj a.val b.val ∨ (a.val = u ∧ G.Adj v b.val) ∨ (b.val = u ∧ G.Adj a.val v))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma identifyGraph_minDeg {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (u v : Fin n) (huv : u ≠ v)
    (hdisjN : Disjoint (G.neighborFinset u) (G.neighborFinset v)) :
    3 ≤ (identifyGraph G u v).minDegree := by
  let Q := identifyGraph G u v
  have : Nonempty {x : Fin n // x ≠ v} := ⟨⟨u, huv⟩⟩
  apply Q.le_minDegree_of_forall_le_degree 3
  intro a
  rw [← Q.card_neighborFinset_eq_degree a]
  by_cases hau : a.val = u
  · by_cases huv_adj : G.Adj u v
    · let Su := (G.neighborFinset u).erase v
      let Sv := (G.neighborFinset v).erase u
      have hdisjS : Disjoint Su Sv := hdisjN.mono (erase_subset _ _) (erase_subset _ _)
      let emb : {x : Fin n // x ∈ Su ∪ Sv} ↪ {x : Fin n // x ≠ v} :=
        ⟨fun x => ⟨x.val, by
          have hx := x.property; rw [mem_union] at hx
          rcases hx with h1 | h2
          · exact (mem_erase.mp h1).1
          · exact ((G.mem_neighborFinset v x.val).mp (mem_erase.mp h2).2).ne.symm⟩,
         fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
      have hsub : (Su ∪ Sv).attach.map emb ⊆ Q.neighborFinset a := by
        intro w hw; rw [mem_map] at hw; obtain ⟨⟨x, hx⟩, _, rfl⟩ := hw
        rw [mem_neighborFinset]; rw [mem_union] at hx
        rcases hx with h1 | h2
        · rw [mem_erase, mem_neighborFinset] at h1
          exact ⟨fun heq => h1.2.ne.symm ((congrArg Subtype.val heq).symm.trans hau), Or.inl (hau ▸ h1.2)⟩
        · rw [mem_erase, mem_neighborFinset] at h2
          exact ⟨fun heq => h2.1 ((congrArg Subtype.val heq).symm.trans hau), Or.inr (Or.inl ⟨hau, h2.2⟩)⟩
      have hcu : 2 ≤ Su.card := by
        have h3 := hmin.trans (G.minDegree_le_degree u)
        rw [← G.card_neighborFinset_eq_degree u] at h3
        rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv_adj)]; omega
      have hcv : 2 ≤ Sv.card := by
        have h3 := hmin.trans (G.minDegree_le_degree v)
        rw [← G.card_neighborFinset_eq_degree v] at h3
        rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv_adj.symm)]; omega
      have hle := card_le_card hsub
      rw [card_map, card_attach, card_union_of_disjoint hdisjS] at hle
      omega
    · let emb : {x : Fin n // x ∈ G.neighborFinset u} ↪ {x : Fin n // x ≠ v} :=
        ⟨fun x => ⟨x.val, fun hxv => huv_adj (hxv ▸ (G.mem_neighborFinset u x.val).mp x.property)⟩,
         fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
      have hsub : (G.neighborFinset u).attach.map emb ⊆ Q.neighborFinset a := by
        intro w hw; rw [mem_map] at hw; obtain ⟨⟨x, hx⟩, _, rfl⟩ := hw
        rw [mem_neighborFinset]
        have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
        exact ⟨fun heq => hux.ne.symm ((congrArg Subtype.val heq).symm.trans hau), Or.inl (hau ▸ hux)⟩
      have hle := card_le_card hsub
      rw [card_map, card_attach, G.card_neighborFinset_eq_degree u] at hle
      exact (hmin.trans (G.minDegree_le_degree u)).trans hle
  · let proj : Fin n → {x : Fin n // x ≠ v} := fun y => if hy : y = v then ⟨u, huv⟩ else ⟨y, hy⟩
    have hcard : (G.neighborFinset a.val).card ≤ (Q.neighborFinset a).card := by
      refine Finset.card_le_card_of_injOn proj ?_ ?_
      · intro y hy
        rw [mem_coe, mem_neighborFinset] at hy ⊢
        by_cases hyv : y = v
        · subst hyv; simp only [proj, dif_pos rfl]
          exact ⟨fun heq => hau (congrArg Subtype.val heq), Or.inr (Or.inr ⟨rfl, hy⟩)⟩
        · simp only [proj, dif_neg hyv]
          exact ⟨fun heq => hy.ne (congrArg Subtype.val heq), Or.inl hy⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [mem_coe, mem_neighborFinset] at hy₁ hy₂
        have hv := congrArg Subtype.val heq
        by_cases h1 : y₁ = v <;> by_cases h2 : y₂ = v
        · exact h1.trans h2.symm
        · exfalso; simp only [proj, dif_pos h1, dif_neg h2] at hv
          rw [h1] at hy₁; rw [← hv] at hy₂
          exact Finset.disjoint_left.mp hdisjN
            ((G.mem_neighborFinset u a.val).mpr hy₂.symm)
            ((G.mem_neighborFinset v a.val).mpr hy₁.symm)
        · exfalso; simp only [proj, dif_neg h1, dif_pos h2] at hv
          rw [hv] at hy₁; rw [h2] at hy₂
          exact Finset.disjoint_left.mp hdisjN
            ((G.mem_neighborFinset u a.val).mpr hy₁.symm)
            ((G.mem_neighborFinset v a.val).mpr hy₂.symm)
        · simp only [proj, dif_neg h1, dif_neg h2] at hv; exact hv
    rw [G.card_neighborFinset_eq_degree a.val] at hcard
    exact (hmin.trans (G.minDegree_le_degree a.val)).trans hcard

private lemma identify_lift_avoid {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    {a b : {x : Fin n // x ≠ v}} (q : (identifyGraph G u v).Walk a b)
    (hnot : (⟨u, huv⟩ : {x : Fin n // x ≠ v}) ∉ q.support) :
    ∃ (qG : G.Walk a.val b.val), qG.length = q.length ∧ qG.support = q.support.map Subtype.val := by
  induction q with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y z hxy q ih =>
    have hxne : x ≠ ⟨u, huv⟩ := fun h => hnot (by simp [Walk.support_cons, h])
    have hnot' : (⟨u, huv⟩ : {x : Fin n // x ≠ v}) ∉ q.support := fun h => hnot (by simp [Walk.support_cons, h])
    have hyne : y ≠ ⟨u, huv⟩ := fun h => hnot' (h ▸ Walk.start_mem_support q)
    have hxyG : G.Adj x.val y.val := by
      rcases hxy.2 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd (Subtype.ext h1) hxne
      · exact absurd (Subtype.ext h1) hyne
    obtain ⟨qG, hql, hqs⟩ := ih hnot'
    exact ⟨Walk.cons hxyG qG, by simp [hql], by simp [Walk.support_cons, hqs]⟩

private lemma identify_unzip_path {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (u v : Fin n) (huv : u ≠ v)
    (hdisjN : Disjoint (G.neighborFinset u) (G.neighborFinset v)) :
    ∃ (k : ℕ) (p : G.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  let Q := identifyGraph G u v
  have hQmin : 3 ≤ Q.minDegree := identifyGraph_minDeg G hmin u v huv hdisjN
  have hWcard : Fintype.card {x : Fin n // x ≠ v} < n := by
    have hlt := Fintype.card_lt_of_injective_of_notMem (fun x : {x : Fin n // x ≠ v} => x.val)
      Subtype.val_injective (b := v) (fun ⟨x, hx⟩ => x.property hx)
    simpa [Fintype.card_fin] using hlt
  let e := (Fintype.equivFin {x : Fin n // x ≠ v}).symm
  let Q' := Q.comap e
  let iso : Q' ≃g Q := SimpleGraph.Iso.comap e Q
  have hQ'min : 3 ≤ Q'.minDegree := hQmin.trans iso.minDegree_eq.ge
  obtain ⟨k, w₀, c, hk, hc, hlen⟩ := hasPow2Cycle_of_iso iso (hminimal Q' hWcard hQ'min)
  have h4le : 4 ≤ 2 ^ k := pow2_ge_four hk
  let u₀ : {x : Fin n // x ≠ v} := ⟨u, huv⟩
  by_cases hu_mem : u₀ ∈ c.support
  · let c' := c.rotate u₀ hu_mem
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hu_mem).mpr hc
    have hc'_len : c'.length = 2 ^ k := by simp [c', hlen]
    cases hce : c' with
    | nil => exact absurd hce hc'.ne_nil
    | @cons _ b₁ _ hadj₁ rest =>
      have hrest_len : rest.length = 2 ^ k - 1 := by
        rw [hce, Walk.length_cons] at hc'_len; omega
      have htail_nodup : rest.support.Nodup := by
        have hnd := hc'.support_nodup
        rw [hce, Walk.support_cons, List.tail_cons] at hnd
        exact hnd
      cases hre : rest.reverse with
      | nil =>
        have h0 : rest.length = 0 := by have := congrArg Walk.length hre; simpa using this
        omega
      | @cons _ b₂ _ hadj₂ mid_rev =>
        let mid : Q.Walk b₁ b₂ := mid_rev.reverse
        have hmid_len : mid.length = 2 ^ k - 2 := by
          have h1 := congrArg Walk.length hre
          simp only [Walk.length_reverse, Walk.length_cons] at h1
          simp only [mid, Walk.length_reverse]; omega
        have hsupp_eq : rest.support = mid.support ++ [u₀] := by
          have h1 := congrArg Walk.support hre
          rw [Walk.support_reverse, Walk.support_cons] at h1
          have h2 := congrArg List.reverse h1
          simp only [List.reverse_reverse, List.reverse_cons] at h2
          rwa [← Walk.support_reverse] at h2
        rw [hsupp_eq, List.nodup_append] at htail_nodup
        have hmid_nodup : mid.support.Nodup := htail_nodup.1
        have hu₀_not_mid : u₀ ∉ mid.support := fun hm =>
          htail_nodup.2.2 u₀ hm u₀ (by simp) rfl
        obtain ⟨midG, hmidG_len, hmidG_supp⟩ := identify_lift_avoid G u v huv mid hu₀_not_mid
        have hmidG_nodup : midG.support.Nodup := by
          rw [hmidG_supp]; exact hmid_nodup.map Subtype.val_injective
        have hu_not_midG : u ∉ midG.support := by
          rw [hmidG_supp, List.mem_map]; rintro ⟨x, hx, hxu⟩
          exact hu₀_not_mid (Subtype.ext (show x.val = u₀.val from hxu) ▸ hx)
        have hv_not_midG : v ∉ midG.support := by
          rw [hmidG_supp, List.mem_map]; rintro ⟨x, _, hxv⟩; exact x.property hxv
        have hb1_adj : G.Adj u b₁.val ∨ G.Adj v b₁.val := by
          rcases hadj₁.2 with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd (Subtype.ext h1) hadj₁.1.symm
        have hb2_adj : G.Adj u b₂.val ∨ G.Adj v b₂.val := by
          rcases hadj₂.2 with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd (Subtype.ext h1) hadj₂.1.symm
        have closeSame : ∀ (x : Fin n), x ∉ midG.support → G.Adj x b₁.val → G.Adj x b₂.val → False := by
          intro x hxnot hx1 hx2
          let cyc : G.Walk x x := Walk.cons hx1 (midG.append (Walk.cons hx2.symm Walk.nil))
          have hcyc_len : cyc.length = 2 ^ k := by
            simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_nil, hmidG_len, hmid_len]; omega
          have hcyc_isCyc : cyc.IsCycle := by
            rw [Walk.isCycle_iff_isPath_tail_and_le_length]
            refine ⟨?_, by omega⟩
            rw [Walk.isPath_def, Walk.support_tail_of_not_nil cyc Walk.not_nil_cons]
            simp only [cyc, Walk.support_cons, List.tail_cons]
            have hsupp : (midG.append (Walk.cons hx2.symm Walk.nil)).support = midG.support ++ [x] := by
              rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
            rw [hsupp, List.nodup_append]
            exact ⟨hmidG_nodup, List.nodup_singleton x, fun a ha b hb heq => by
              rw [List.mem_singleton] at hb; subst hb; subst heq; exact hxnot ha⟩
          exact hno ⟨k, x, cyc, hk, hcyc_isCyc, hcyc_len⟩
        rcases hb1_adj with h1u | h1v <;> rcases hb2_adj with h2u | h2v
        · exact False.elim (closeSame u hu_not_midG h1u h2u)
        · let p : G.Walk u v := Walk.cons h1u (midG.append (Walk.cons h2v.symm Walk.nil))
          refine ⟨k, p, hk, ?_, ?_⟩
          · rw [Walk.isPath_def]
            have hsupp : p.support = u :: (midG.support ++ [v]) := by
              simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons]
            rw [hsupp, List.nodup_cons, List.nodup_append]
            refine ⟨fun hmem => by
              rw [List.mem_append, List.mem_singleton] at hmem
              exact hmem.elim hu_not_midG huv,
              hmidG_nodup, List.nodup_singleton v, fun a ha b hb heq => by
              rw [List.mem_singleton] at hb; subst hb; subst heq; exact hv_not_midG ha⟩
          · simp only [p, Walk.length_cons, Walk.length_append, Walk.length_nil, hmidG_len, hmid_len]; omega
        · let q : G.Walk v u := Walk.cons h1v (midG.append (Walk.cons h2u.symm Walk.nil))
          have hq_path : q.IsPath := by
            rw [Walk.isPath_def]
            have hsupp : q.support = v :: (midG.support ++ [u]) := by
              simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons]
            rw [hsupp, List.nodup_cons, List.nodup_append]
            refine ⟨fun hmem => by
              rw [List.mem_append, List.mem_singleton] at hmem
              exact hmem.elim hv_not_midG huv.symm,
              hmidG_nodup, List.nodup_singleton u, fun a ha b hb heq => by
              rw [List.mem_singleton] at hb; subst hb; subst heq; exact hu_not_midG ha⟩
          refine ⟨k, q.reverse, hk, hq_path.reverse, ?_⟩
          simp only [q, Walk.length_reverse, Walk.length_cons, Walk.length_append, Walk.length_nil,
            hmidG_len, hmid_len]; omega
        · exact False.elim (closeSame v hv_not_midG h1v h2v)
  · exfalso
    obtain ⟨cG, hcG_len, hcG_supp⟩ := identify_lift_avoid G u v huv c hu_mem
    have hcG_cyc : cG.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by omega⟩
      rw [Walk.isPath_def]
      have htail_supp : cG.tail.support = cG.support.tail := by
        cases hc_ne : cG with
        | nil => exfalso; have := hcG_len.trans hlen; rw [hc_ne, Walk.length_nil] at this; omega
        | cons _ _ => exact Walk.support_tail_of_not_nil _ Walk.not_nil_cons
      rw [htail_supp, hcG_supp, ← List.map_tail]
      exact hc.support_nodup.map Subtype.val_injective
    exact hno ⟨k, w₀.val, cG, hk, hcG_cyc, hcG_len.trans hlen⟩

/-- **THEOREM 1 (UNIVERSAL POWER-OF-2 DISTANCE PATHS):**
In any minimum-order counterexample `G` to `Erdos64.erdos_64`, every pair of vertices `u, v`
at distance ≥ 3 is joined by a simple path of length `2^k` (`k ≥ 2`). -/
theorem pow2_dist_ge_three {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (u v : Fin n) (huv : u ≠ v) (_hnadj : ¬ G.Adj u v)
    (hdisjN : Disjoint (G.neighborFinset u) (G.neighborFinset v)) :
    ∃ (k : ℕ) (p : G.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k :=
  identify_unzip_path G hmin hno hminimal u v huv hdisjN

/-- **THEOREM 2 (NON-TRIANGLE EDGE ON `C_{2^k + 1}`):**
In any minimum-order counterexample `G` to `Erdos64.erdos_64`, every edge `u v` not in any triangle
lies on a simple cycle of length `2^k + 1` (`k ≥ 2`). -/
theorem non_triangle_edge_on_pow2_plus_one {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (u v : Fin n) (hadj : G.Adj u v)
    (hdisjN : Disjoint (G.neighborFinset u) (G.neighborFinset v)) :
    ∃ (k : ℕ) (c : G.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges := by
  obtain ⟨k, p, hk, hp, hplen⟩ := identify_unzip_path G hmin hno hminimal u v hadj.ne hdisjN
  have h4le : 4 ≤ 2 ^ k := pow2_ge_four hk
  let c : G.Walk u u := Walk.cons hadj p.reverse
  refine ⟨k, c, hk, ?_, by simp [c, hplen], by simp [c, Walk.edges_cons]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c, hplen]; omega⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil c Walk.not_nil_cons]
  simp only [c, Walk.support_cons, List.tail_cons]
  exact hp.reverse.support_nodup

/- 3. Cycle Extraction & Arithmetic for Pentagon-Quotient 2-Degeneracy -/

private lemma cycle_to_fin_ring {V : Type*} {G : SimpleGraph V} {w : V}
    (c : G.Walk w w) (hc : c.IsCycle) :
    ∃ (L : ℕ) (_ : NeZero L) (q : Fin L → V),
      L = c.length ∧ 3 ≤ L ∧ Function.Injective q ∧ ∀ i : Fin L, G.Adj (q i) (q (i + 1)) := by
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hsupp_len : c.support.length = c.length + 1 := c.length_support
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hsupp_len]; omega
  let q : Fin c.length → V := fun i => c.support[i.val]'(by omega)
  refine ⟨c.length, this, q, rfl, hL3, ?_, ?_⟩
  · have hnd : c.support.dropLast.Nodup := by
      have h1 := hc.support_nodup
      have hlast : c.support.getLast (Walk.support_ne_nil c) = w := Walk.getLast_support c
      have hcons : c.support = w :: c.support.tail := by
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ _ => rfl
      have hne : c.support.tail ≠ [] := by
        intro hemp; have := congrArg List.length hemp; simp only [List.length_nil] at this; omega
      have hdrop : c.support.dropLast = w :: c.support.tail.dropLast := by
        conv_lhs => rw [hcons]
        exact List.dropLast_cons_of_ne_nil hne
      have hgl : c.support.tail.getLast hne = w := by
        have hlc := List.getLast_cons (a := w) hne
        rw [← hlc]
        have htmp : (w :: c.support.tail).getLast (List.cons_ne_nil w c.support.tail) =
            c.support.getLast (Walk.support_ne_nil c) := by
          congr 1; exact hcons.symm
        exact htmp.trans hlast
      have htail_eq : c.support.tail = c.support.tail.dropLast ++ [w] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne, hgl]
      rw [htail_eq, List.nodup_append] at h1
      rw [hdrop, List.nodup_cons]
      exact ⟨fun hw => h1.2.2 w hw w (by simp) rfl, h1.1⟩
    intro i j hij
    have hi : i.val < c.support.dropLast.length := by rw [List.length_dropLast, hsupp_len]; omega
    have hj : j.val < c.support.dropLast.length := by rw [List.length_dropLast, hsupp_len]; omega
    have heq : c.support.dropLast[i.val]'hi = c.support.dropLast[j.val]'hj := by
      simpa only [List.getElem_dropLast] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · intro i
    have hchain : c.support.IsChain G.Adj := c.isChain_adj_support
    by_cases hlt : i.val + 1 < c.length
    · have hi1 : (i + 1 : Fin c.length).val = i.val + 1 := by
        rw [Fin.val_add, fin_val_one_of_gt (by omega), Nat.mod_eq_of_lt hlt]
      have hstep := List.isChain_iff_getElem.mp hchain i.val (by omega)
      simpa only [q, hi1] using hstep
    · have hlast_i : i.val = c.length - 1 := by omega
      have hi1 : (i + 1 : Fin c.length).val = 0 := by
        rw [Fin.val_add, fin_val_one_of_gt (by omega), hlast_i,
          show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
      have hstep := List.isChain_iff_getElem.mp hchain i.val (by omega)
      have hgl : c.support[i.val + 1]'(by omega) = c.support[0]'(by omega) := by
        have h1 : c.support[i.val + 1]'(by omega) = c.support.getLast (Walk.support_ne_nil c) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have h2 : c.support[0]'(by omega) = c.support.head (Walk.support_ne_nil c) := by
          rw [List.head_eq_getElem]
        rw [h1, h2, Walk.getLast_support, Walk.head_support]
      simpa only [q, hi1, ← hgl] using hstep

private lemma pentagon_arithmetic {L k : ℕ} (_hk : 2 ≤ k) (hL : L = 2 ^ k) (isAdj : Fin L → Bool) :
    ∃ (pick : Fin L → Bool),
      (∑ r : Fin L,
        if isAdj r then (if pick r then 5 else 2) else (if pick r then 4 else 3)) = 2 ^ (k + 1) ∨
      (∑ r : Fin L,
        if isAdj r then (if pick r then 5 else 2) else (if pick r then 4 else 3)) = 2 ^ (k + 2) := by
  let A : Finset (Fin L) := Finset.univ.filter (fun r => isAdj r = true)
  let B : Finset (Fin L) := Finset.univ.filter (fun r => isAdj r = false)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro r hA hB
    rw [mem_filter] at hA hB; rw [hA.2] at hB; exact Bool.noConfusion hB.2
  have hAB_union : A ∪ B = Finset.univ := by
    ext r; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; cases isAdj r <;> simp
  have hAB_sum : A.card + B.card = L := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, card_univ, Fintype.card_fin]
  by_cases hB0 : B.card = 0
  · refine ⟨fun _ => false, Or.inl ?_⟩
    have hall : ∀ r : Fin L, isAdj r = true := by
      intro r
      cases h : isAdj r
      · exfalso
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, h⟩⟩
        omega
      · rfl
    calc ∑ r : Fin L, (if isAdj r then 2 else 3)
        = ∑ _r : Fin L, 2 := Finset.sum_congr rfl fun r _ => by simp [hall r]
      _ = 2 * L := by simp [mul_comm]
      _ = 2 ^ (k + 1) := by rw [hL, pow_succ, mul_comm]
  · have hrem_le : A.card % 3 ≤ B.card := by
      by_cases hB1 : B.card = 1
      · have hnot0 : L % 3 ≠ 0 := by
          intro h0
          have hd : 3 ∣ 2 ^ k := hL ▸ Nat.dvd_of_mod_eq_zero h0
          have hp : Nat.Prime 3 := by decide
          have h32 : 3 ∣ 2 := hp.dvd_of_dvd_pow hd
          omega
        omega
      · omega
    obtain ⟨As, hAs_sub, hAs_card⟩ := Finset.exists_subset_card_eq (Nat.div_le_self A.card 3)
    obtain ⟨Bs, hBs_sub, hBs_card⟩ := Finset.exists_subset_card_eq hrem_le
    let pick : Fin L → Bool := fun r =>
      if isAdj r then decide (r ∉ As) else decide (r ∉ Bs)
    refine ⟨pick, Or.inr ?_⟩
    have hsplit : ∑ r : Fin L, (if isAdj r then (if pick r then 5 else 2) else (if pick r then 4 else 3)) =
        (∑ r ∈ A, if r ∈ As then 2 else 5) + (∑ r ∈ B, if r ∈ Bs then 3 else 4) := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hT : isAdj r = true := (mem_filter.mp hr).2
        by_cases hm : r ∈ As <;> simp [pick, hT, hm]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hF : isAdj r = false := (mem_filter.mp hr).2
        by_cases hm : r ∈ Bs <;> simp [pick, hF, hm]
    rw [hsplit]
    have hsumA : ∑ r ∈ A, (if r ∈ As then 2 else 5) = 5 * A.card - 3 * As.card := by
      have h1 : (∑ r ∈ A, if r ∈ As then 2 else 5) + 3 * As.card = 5 * A.card := by
        have h2 : ∑ r ∈ A, ((if r ∈ As then 2 else 5) + (if r ∈ As then 3 else 0)) = ∑ _r ∈ A, 5 :=
          Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
        rw [Finset.sum_add_distrib] at h2
        have h3 : ∑ r ∈ A, (if r ∈ As then 3 else 0) = 3 * As.card := by
          rw [← Finset.sum_filter,
            show A.filter (· ∈ As) = As from Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAs_sub)]
          simp [mul_comm]
        rw [h3] at h2; simpa [mul_comm] using h2
      omega
    have hsumB : ∑ r ∈ B, (if r ∈ Bs then 3 else 4) = 4 * B.card - Bs.card := by
      have h1 : (∑ r ∈ B, if r ∈ Bs then 3 else 4) + Bs.card = 4 * B.card := by
        have h2 : ∑ r ∈ B, ((if r ∈ Bs then 3 else 4) + (if r ∈ Bs then 1 else 0)) = ∑ _r ∈ B, 4 :=
          Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
        rw [Finset.sum_add_distrib] at h2
        have h3 : ∑ r ∈ B, (if r ∈ Bs then 1 else 0) = Bs.card := by
          rw [← Finset.sum_filter,
            show B.filter (· ∈ Bs) = Bs from Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hBs_sub)]
          simp
        rw [h3] at h2; simpa [mul_comm] using h2
      omega
    rw [hsumA, hsumB, hAs_card, hBs_card]
    have hdiv : 3 * (A.card / 3) + A.card % 3 = A.card := Nat.div_add_mod A.card 3
    have h4L : 4 * L = 2 ^ (k + 2) := by rw [hL, pow_succ, pow_succ]; ring
    omega

private def finArc {m : ℕ} [NeZero m] (a : Fin m) (dir : Bool) (steps : ℕ) : List (Fin m) :=
  (List.range (steps + 1)).map (fun (j : ℕ) => if dir then a + Fin.ofNat m j else a - Fin.ofNat m j)

private lemma finArc_length {m : ℕ} [NeZero m] (a : Fin m) (dir : Bool) (steps : ℕ) :
    (finArc a dir steps).length = steps + 1 := by
  simp [finArc]

private lemma finArc_getElem {m : ℕ} [NeZero m] (a : Fin m) (dir : Bool) (steps : ℕ)
    (j : ℕ) (hj : j < (finArc a dir steps).length) :
    (finArc a dir steps)[j]'hj = if dir then a + Fin.ofNat m j else a - Fin.ofNat m j := by
  simp [finArc]

private lemma finArc_nodup {m : ℕ} [NeZero m] (a : Fin m) (dir : Bool) (steps : ℕ)
    (hsteps : steps < m) : (finArc a dir steps).Nodup := by
  unfold finArc
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [List.mem_range] at hj₁ hj₂
  have hcast : Fin.ofNat m j₁ = Fin.ofNat m j₂ := by
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact sub_right_inj.mp heq
    · simp only [↓reduceIte] at heq
      exact add_left_cancel heq
  have hv := congrArg Fin.val hcast
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : j₁ < m),
    Nat.mod_eq_of_lt (by omega : j₂ < m)] at hv
  exact hv

private lemma fin5_ofNat_succ (j : ℕ) : Fin.ofNat 5 (j + 1) = Fin.ofNat 5 j + 1 := by
  apply Fin.ext
  change (j + 1) % 5 = (j % 5 + 1) % 5
  omega

private def packQuotient {n t r : ℕ} (G : SimpleGraph (Fin n)) (P : Fin t → Fin r → Fin n) :
    SimpleGraph (Fin t) where
  Adj i j := i ≠ j ∧ ∃ a b : Fin r, G.Adj (P i a) (P j b)
  symm := ⟨fun _ _ ⟨hne, a, b, h⟩ => ⟨hne.symm, b, a, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **THEOREM 3 (PENTAGON-QUOTIENT 2-DEGENERACY):**
In any minimum-order counterexample `G` to `Erdos64.erdos_64`, for any vertex-disjoint packing
of `t` degree-3 pentagons `P : Fin t → Fin 5 → Fin n`, the simple quotient graph on `Fin t`
has NO nonempty induced subgraph of minimum degree ≥ 3 (i.e., it is 2-degenerate). -/
theorem pentagon_quotient_two_degenerate {n t : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (P : Fin t → Fin 5 → Fin n)
    (hP_inj : ∀ i j a b, P i a = P j b → i = j ∧ a = b)
    (hP_adj : ∀ i (a : Fin 5), G.Adj (P i a) (P i (a + 1)))
    (hP_deg : ∀ i (a : Fin 5), G.degree (P i a) = 3)
    (S : Finset (Fin t)) (hSne : S.Nonempty) :
    ((packQuotient G P).induce (S : Set (Fin t))).minDegree < 3 := by
  let Q := packQuotient G P
  by_contra hge
  push Not at hge
  have ht_le : 5 * t ≤ n := by
    have hinj : Function.Injective (fun p : Fin t × Fin 5 => P p.1 p.2) := by
      intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq; obtain ⟨rfl, rfl⟩ := hP_inj i₁ i₂ a₁ a₂ heq; rfl
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [Fintype.card_prod, Fintype.card_fin] at hcard; omega
  have hSlt : Fintype.card S < n := by
    have h1 : S.card ≤ t := by simpa using Finset.card_le_univ S
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    simp only [Fintype.card_coe]; omega
  let M := Q.induce (S : Set (Fin t))
  let e := (Fintype.equivFin S).symm
  let M' := M.comap e
  let iso : M' ≃g M := SimpleGraph.Iso.comap e M
  have hM'min : 3 ≤ M'.minDegree := hge.trans iso.minDegree_eq.ge
  obtain ⟨k, w₀, cM, hk, hcM, hlenM⟩ := hasPow2Cycle_of_iso iso (hminimal M' hSlt hM'min)
  let c : Q.Walk w₀.val w₀.val := cM.map ⟨Subtype.val, fun h => h⟩
  have hc : c.IsCycle := hcM.map Subtype.val_injective
  have hlen : c.length = 2 ^ k := by simpa [c] using hlenM
  obtain ⟨L, hLnz, q, hLq, hL3, hq_inj, hq_adj⟩ := cycle_to_fin_ring c hc
  have hL_eq : L = 2 ^ k := hLq.trans hlen
  have h4le : 4 ≤ L := hL_eq ▸ pow2_ge_four hk
  have hedge_ex : ∀ r : Fin L, ∃ ab : Fin 5 × Fin 5, G.Adj (P (q r) ab.1) (P (q (r + 1)) ab.2) := by
    intro r; obtain ⟨_, a, b, h⟩ := hq_adj r; exact ⟨(a, b), h⟩
  let outV (r : Fin L) : Fin 5 := (Classical.choose (hedge_ex r)).1
  let inV (r : Fin L) : Fin 5 := (Classical.choose (hedge_ex (r - 1))).2
  have hcross : ∀ r : Fin L, G.Adj (P (q r) (outV r)) (P (q (r + 1)) (inV (r + 1))) := by
    intro r; have h := Classical.choose_spec (hedge_ex r)
    simpa only [outV, inV, add_sub_cancel_right] using h
  have hin_ne_out : ∀ r : Fin L, inV r ≠ outV r := by
    intro r heq
    let a := outV r
    let v := P (q r) a
    have h1 : G.Adj v (P (q r) (a + 1)) := hP_adj (q r) a
    have h2 : G.Adj v (P (q r) (a - 1)) := by
      have := (hP_adj (q r) (a - 1)).symm; rwa [sub_add_cancel] at this
    have h3 : G.Adj v (P (q (r + 1)) (inV (r + 1))) := hcross r
    have h4 : G.Adj v (P (q (r - 1)) (outV (r - 1))) := by
      have := (hcross (r - 1)).symm; rwa [sub_add_cancel, heq] at this
    have hr_ne_p : r ≠ r + 1 := fin_ne_add_one (by omega) r
    have hr_ne_m : r ≠ r - 1 := fun h => fin_ne_add_one (by omega) (r - 1) (by rw [sub_add_cancel]; exact h.symm)
    have hp_ne_m : r + 1 ≠ r - 1 := fin_add_one_ne_sub_one (by omega) r
    have ha_ne : a + 1 ≠ a - 1 := fin5_add_one_ne_sub_one a
    have hsub : ({P (q r) (a + 1), P (q r) (a - 1), P (q (r + 1)) (inV (r + 1)),
                  P (q (r - 1)) (outV (r - 1))} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({P (q r) (a + 1), P (q r) (a - 1), P (q (r + 1)) (inV (r + 1)),
                    P (q (r - 1)) (outV (r - 1))} : Finset (Fin n)).card = 4 := by
      have n12 : P (q r) (a + 1) ≠ P (q r) (a - 1) := fun h => ha_ne (hP_inj _ _ _ _ h).2
      have n13 : P (q r) (a + 1) ≠ P (q (r + 1)) (inV (r + 1)) := fun h => hr_ne_p (hq_inj (hP_inj _ _ _ _ h).1)
      have n14 : P (q r) (a + 1) ≠ P (q (r - 1)) (outV (r - 1)) := fun h => hr_ne_m (hq_inj (hP_inj _ _ _ _ h).1)
      have n23 : P (q r) (a - 1) ≠ P (q (r + 1)) (inV (r + 1)) := fun h => hr_ne_p (hq_inj (hP_inj _ _ _ _ h).1)
      have n24 : P (q r) (a - 1) ≠ P (q (r - 1)) (outV (r - 1)) := fun h => hr_ne_m (hq_inj (hP_inj _ _ _ _ h).1)
      have n34 : P (q (r + 1)) (inV (r + 1)) ≠ P (q (r - 1)) (outV (r - 1)) := fun h => hp_ne_m (hq_inj (hP_inj _ _ _ _ h).1)
      simp [card_insert_of_notMem, n12, n13, n14, n23, n24, n34]
    have hle := card_le_card hsub
    rw [hcard4, G.card_neighborFinset_eq_degree v, hP_deg (q r) a] at hle; omega
  let fwd (r : Fin L) : ℕ := (outV r - inV r).val
  have hfwd_bounds : ∀ r, 1 ≤ fwd r ∧ fwd r ≤ 4 := by
    intro r
    have hne : outV r - inV r ≠ 0 := sub_ne_zero.mpr (hin_ne_out r).symm
    have hlt : (outV r - inV r).val < 5 := (outV r - inV r).isLt
    have hpos : (outV r - inV r).val ≠ 0 := fun h => hne (Fin.ext h)
    dsimp only [fwd]
    exact ⟨by omega, by omega⟩
  let isAdj (r : Fin L) : Bool := decide (fwd r = 1 ∨ fwd r = 4)
  obtain ⟨pick, hpick_sum⟩ := pentagon_arithmetic hk hL_eq isAdj
  let useFwd (r : Fin L) : Bool := if pick r then decide (3 ≤ fwd r) else decide (fwd r ≤ 2)
  let steps (r : Fin L) : ℕ := if useFwd r then fwd r else 5 - fwd r
  have hsteps_eq : ∀ r, steps r + 1 =
      if isAdj r then (if pick r then 5 else 2) else (if pick r then 4 else 3) := fun r =>
    pentagon_steps_eq (fwd r) (hfwd_bounds r).1 (hfwd_bounds r).2 (pick r)
  have hsteps_lt5 : ∀ r, steps r < 5 := by
    intro r; have ⟨h1, h4⟩ := hfwd_bounds r; dsimp [steps]; split_ifs <;> omega
  let block (r : Fin L) : List (Fin n) := (finArc (inV r) (useFwd r) (steps r)).map (P (q r))
  have hblock_len : ∀ r, (block r).length = steps r + 1 := fun r => by simp [block, finArc_length]
  have hblock_ne : ∀ r, block r ≠ [] := fun r h => by
    have := congrArg List.length h; rw [hblock_len] at this; simp at this
  have hblock_head : ∀ r, (block r).head (hblock_ne r) = P (q r) (inV r) := fun r => by
    rw [List.head_eq_getElem]
    simp only [block, List.getElem_map, finArc_getElem]
    congr 1; split_ifs <;> simp
  have hblock_last : ∀ r, (block r).getLast (hblock_ne r) = P (q r) (outV r) := by
    intro r; rw [List.getLast_eq_getElem]
    simp only [block, List.getElem_map, List.length_map, finArc_length, Nat.add_sub_cancel, finArc_getElem]
    congr 1; dsimp only [steps]; split_ifs with hdir
    · have hof : Fin.ofNat 5 (fwd r) = outV r - inV r := by
        apply Fin.ext; simp only [Fin.val_ofNat, fwd, Nat.mod_eq_of_lt (outV r - inV r).isLt]
      rw [hof, add_sub_cancel]
    · have h5 : Fin.ofNat 5 (5 - fwd r) = -(outV r - inV r) := by
        have hlt := (outV r - inV r).isLt
        have hne0 : outV r - inV r ≠ 0 := sub_ne_zero.mpr (hin_ne_out r).symm
        have hne : (outV r - inV r).val ≠ 0 := fun h => hne0 (Fin.ext h)
        apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_neg, fwd, hne0, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h5, sub_neg_eq_add, add_sub_cancel]
  have hblock_chain : ∀ r, (block r).IsChain G.Adj := by
    intro r; apply chain_of_getElem; intro j hj
    simp only [block, List.getElem_map, List.length_map, finArc_length] at hj ⊢
    rw [finArc_getElem, finArc_getElem]
    cases hd : useFwd r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := (hP_adj (q r) (inV r - Fin.ofNat 5 (j + 1))).symm
      have heq : inV r - Fin.ofNat 5 (j + 1) + 1 = inV r - Fin.ofNat 5 j := by
        rw [fin5_ofNat_succ]; abel
      rwa [heq] at h1
    · simp only [↓reduceIte]
      have heq : inV r + Fin.ofNat 5 (j + 1) = inV r + Fin.ofNat 5 j + 1 := by
        rw [fin5_ofNat_succ]; abel
      rw [heq]; exact hP_adj (q r) _
  have hblock_nodup : ∀ r, (block r).Nodup := fun r =>
    (finArc_nodup (inV r) (useFwd r) (steps r) (hsteps_lt5 r)).map
      (fun a b hab => (hP_inj (q r) (q r) a b hab).2)
  have hblock_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x ∈ block r₁, x ∉ block r₂ := by
    intro r₁ r₂ hne x hx1 hx2
    simp only [block, List.mem_map] at hx1 hx2
    obtain ⟨a₁, _, rfl⟩ := hx1; obtain ⟨a₂, _, heq⟩ := hx2
    exact hne (hq_inj (hP_inj _ _ _ _ heq).1.symm)
  obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_block_ring G hL3 block hblock_ne hblock_chain hblock_nodup hblock_disj
    (fun r => by rw [hblock_last, hblock_head]; exact hcross r)
  have hsum_eq : ∑ r : Fin L, (block r).length =
      ∑ r : Fin L, (if isAdj r then (if pick r then 5 else 2) else (if pick r then 4 else 3)) :=
    Finset.sum_congr rfl fun r _ => (hblock_len r).trans (hsteps_eq r)
  rw [hsum_eq] at hcyclen
  rcases hpick_sum with h1 | h2
  · exact hno ⟨k + 1, u, cyc, by omega, hcyc, hcyclen.trans h1⟩
  · exact hno ⟨k + 2, u, cyc, by omega, hcyc, hcyclen.trans h2⟩

/- 4. Triangle-Dominated Ban & Triangle-Quotient 2-Degeneracy -/

private def triMixedQuotient {n t : ℕ} (G : SimpleGraph (Fin n)) (T : Fin t → Fin 3 → Fin n)
    (I : Finset (Fin n)) : SimpleGraph (Fin t ⊕ I) where
  Adj p₁ p₂ := match p₁, p₂ with
    | Sum.inl i, Sum.inl j => i ≠ j ∧ ∃ a b : Fin 3, G.Adj (T i a) (T j b)
    | Sum.inl i, Sum.inr x => ∃ a : Fin 3, G.Adj (T i a) x.val
    | Sum.inr x, Sum.inl j => ∃ b : Fin 3, G.Adj x.val (T j b)
    | Sum.inr x, Sum.inr y => G.Adj x.val y.val
  symm := ⟨fun p₁ p₂ h => by
    cases p₁ <;> cases p₂
    · obtain ⟨hne, a, b, h⟩ := h; exact ⟨hne.symm, b, a, h.symm⟩
    · obtain ⟨a, h⟩ := h; exact ⟨a, h.symm⟩
    · obtain ⟨b, h⟩ := h; exact ⟨b, h.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun p h => by
    cases p
    · exact h.1 rfl
    · exact G.loopless.irrefl _ h⟩

private lemma triangle_quotient_lift {n t L k : ℕ} [NeZero L] (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (T : Fin t → Fin 3 → Fin n)
    (hT_inj : ∀ i j a b, T i a = T j b → i = j ∧ a = b)
    (hT_adj : ∀ i (a : Fin 3), G.Adj (T i a) (T i (a + 1)))
    (hT_deg : ∀ i (a : Fin 3), G.degree (T i a) = 3)
    (I : Finset (Fin n)) (hI_disj : ∀ x ∈ I, ∀ i a, x ≠ T i a)
    (hk : 2 ≤ k) (hL : L = 2 ^ k)
    (q : Fin L → Fin t ⊕ I) (hq_inj : Function.Injective q)
    (hq_adj : ∀ r : Fin L, (triMixedQuotient G T I).Adj (q r) (q (r + 1)))
    (hcount : (Finset.univ.filter (fun r : Fin L => (q r).isRight)).card ≤
              (Finset.univ.filter (fun r : Fin L => (q r).isLeft)).card) : False := by
  have h4le : 4 ≤ L := hL ▸ pow2_ge_four hk
  have hstep_ex : ∀ r : Fin L,
      ∃ uv : Fin n × Fin n,
        G.Adj uv.1 uv.2 ∧
        (match q r with | Sum.inl i => ∃ a, uv.1 = T i a | Sum.inr x => uv.1 = x.val) ∧
        (match q (r + 1) with | Sum.inl j => ∃ b, uv.2 = T j b | Sum.inr y => uv.2 = y.val) := by
    intro r; have h := hq_adj r
    cases h1 : q r with
    | inl i =>
      cases h2 : q (r + 1) with
      | inl j => rw [h1, h2] at h; obtain ⟨_, a, b, hadj⟩ := h; exact ⟨(T i a, T j b), hadj, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
      | inr y => rw [h1, h2] at h; obtain ⟨a, hadj⟩ := h; exact ⟨(T i a, y.val), hadj, ⟨a, rfl⟩, rfl⟩
    | inr x =>
      cases h2 : q (r + 1) with
      | inl j => rw [h1, h2] at h; obtain ⟨b, hadj⟩ := h; exact ⟨(x.val, T j b), hadj, rfl, ⟨b, rfl⟩⟩
      | inr y => rw [h1, h2] at h; exact ⟨(x.val, y.val), h, rfl, rfl⟩
  let outU (r : Fin L) : Fin n := (Classical.choose (hstep_ex r)).1
  let inU (r : Fin L) : Fin n := (Classical.choose (hstep_ex (r - 1))).2
  have hcross : ∀ r : Fin L, G.Adj (outU r) (inU (r + 1)) := by
    intro r; have h := (Classical.choose_spec (hstep_ex r)).1
    simpa only [outU, inU, add_sub_cancel_right] using h
  have hout_spec : ∀ r : Fin L,
      match q r with | Sum.inl i => ∃ a, outU r = T i a | Sum.inr x => outU r = x.val :=
    fun r => (Classical.choose_spec (hstep_ex r)).2.1
  have hin_spec : ∀ r : Fin L,
      match q r with | Sum.inl i => ∃ a, inU r = T i a | Sum.inr x => inU r = x.val := by
    intro r; have h := (Classical.choose_spec (hstep_ex (r - 1))).2.2
    simpa only [inU, sub_add_cancel] using h
  have hmem_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x y,
      (match q r₁ with | Sum.inl i => ∃ a, x = T i a | Sum.inr z => x = z.val) →
      (match q r₂ with | Sum.inl j => ∃ b, y = T j b | Sum.inr w => y = w.val) → x ≠ y := by
    intro r₁ r₂ hne x y hx hy heq; subst heq
    cases h1 : q r₁ with
    | inl i =>
      cases h2 : q r₂ with
      | inl j =>
        rw [h1] at hx; rw [h2] at hy; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, h⟩ := hy
        have hij := (hT_inj i j a b h).1; subst hij; exact hne (hq_inj (h1.trans h2.symm))
      | inr w =>
        rw [h1] at hx; rw [h2] at hy; obtain ⟨a, rfl⟩ := hx
        exact hI_disj w.val w.property i a hy.symm
    | inr z =>
      cases h2 : q r₂ with
      | inl j =>
        rw [h1] at hx; rw [h2] at hy; obtain ⟨b, hb⟩ := hy
        exact hI_disj z.val z.property j b (hx.symm.trans hb)
      | inr w =>
        rw [h1] at hx; rw [h2] at hy
        exact hne (hq_inj (h1.trans (by rw [h2]; exact congrArg Sum.inr (Subtype.ext (hx.symm.trans hy)))))
  have hin_ne_out_tri : ∀ r i (a b : Fin 3), q r = Sum.inl i → inU r = T i a → outU r = T i b → a ≠ b := by
    intro r i a b hqr ha hb hab; subst hab
    let v := T i a
    have h1 : G.Adj v (T i (a + 1)) := hT_adj i a
    have h2 : G.Adj v (T i (a - 1)) := by
      have := (hT_adj i (a - 1)).symm; rwa [sub_add_cancel] at this
    have h3 : G.Adj v (inU (r + 1)) := by dsimp only [v]; rw [← hb]; exact hcross r
    have h4 : G.Adj v (outU (r - 1)) := by
      have := (hcross (r - 1)).symm; rwa [sub_add_cancel, ha] at this
    have ha_ne : a + 1 ≠ a - 1 := fin3_add_one_ne_sub_one a
    have n12 : T i (a + 1) ≠ T i (a - 1) := fun h => ha_ne (hT_inj i i _ _ h).2
    have n13 : T i (a + 1) ≠ inU (r + 1) :=
      hmem_disj r (r + 1) (fin_ne_add_one (by omega) r) _ _ (by rw [hqr]; exact ⟨a + 1, rfl⟩) (hin_spec (r + 1))
    have n14 : T i (a + 1) ≠ outU (r - 1) :=
      hmem_disj r (r - 1) (fun h => fin_ne_add_one (by omega) (r - 1) (by rw [sub_add_cancel]; exact h.symm)) _ _
        (by rw [hqr]; exact ⟨a + 1, rfl⟩) (hout_spec (r - 1))
    have n23 : T i (a - 1) ≠ inU (r + 1) :=
      hmem_disj r (r + 1) (fin_ne_add_one (by omega) r) _ _ (by rw [hqr]; exact ⟨a - 1, rfl⟩) (hin_spec (r + 1))
    have n24 : T i (a - 1) ≠ outU (r - 1) :=
      hmem_disj r (r - 1) (fun h => fin_ne_add_one (by omega) (r - 1) (by rw [sub_add_cancel]; exact h.symm)) _ _
        (by rw [hqr]; exact ⟨a - 1, rfl⟩) (hout_spec (r - 1))
    have n34 : inU (r + 1) ≠ outU (r - 1) :=
      hmem_disj (r + 1) (r - 1) (fin_add_one_ne_sub_one (by omega) r) _ _ (hin_spec (r + 1)) (hout_spec (r - 1))
    have hsub : ({T i (a + 1), T i (a - 1), inU (r + 1), outU (r - 1)} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({T i (a + 1), T i (a - 1), inU (r + 1), outU (r - 1)} : Finset (Fin n)).card = 4 := by
      simp [card_insert_of_notMem, n12, n13, n14, n23, n24, n34]
    have hle := card_le_card hsub
    rw [hcard4, G.card_neighborFinset_eq_degree v, hT_deg i a] at hle; omega
  let A : Finset (Fin L) := Finset.univ.filter (fun r => (q r).isLeft)
  let B : Finset (Fin L) := Finset.univ.filter (fun r => (q r).isRight)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro r hA hB
    rw [mem_filter] at hA hB; cases hqr : q r <;> simp [hqr] at hA hB
  have hAB_union : A ∪ B = Finset.univ := by
    ext r; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; cases q r <;> simp
  have hAB_sum : A.card + B.card = L := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, card_univ, Fintype.card_fin]
  obtain ⟨Along, hAlong_sub, hAlong_card⟩ := Finset.exists_subset_card_eq (show B.card ≤ A.card from hcount)
  let inA (r : Fin L) : Fin 3 :=
    if h : ∃ i : Fin t, ∃ a : Fin 3, inU r = T i a then
      Classical.choose (Classical.choose_spec h)
    else 0
  let outA (r : Fin L) : Fin 3 :=
    if h : ∃ i : Fin t, ∃ b : Fin 3, outU r = T i b then
      Classical.choose (Classical.choose_spec h)
    else 0
  have hinA_eq : ∀ r i, q r = Sum.inl i → inU r = T i (inA r) := by
    intro r i hqr
    have hex : ∃ i' : Fin t, ∃ a : Fin 3, inU r = T i' a := by
      have h := hin_spec r; rw [hqr] at h; exact ⟨i, h⟩
    have hspec : inU r = T (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)) :=
      Classical.choose_spec (Classical.choose_spec hex)
    have hspec' : ∃ a, inU r = T i a := by have h := hin_spec r; rw [hqr] at h; exact h
    obtain ⟨a₀, ha₀⟩ := hspec'
    have hi_eq : Classical.choose hex = i := (hT_inj _ _ _ _ (hspec.symm.trans ha₀)).1
    dsimp only [inA]; rw [dif_pos hex, ← hi_eq]; exact hspec
  have houtA_eq : ∀ r i, q r = Sum.inl i → outU r = T i (outA r) := by
    intro r i hqr
    have hex : ∃ i' : Fin t, ∃ b : Fin 3, outU r = T i' b := by
      have h := hout_spec r; rw [hqr] at h; exact ⟨i, h⟩
    have hspec : outU r = T (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)) :=
      Classical.choose_spec (Classical.choose_spec hex)
    have hspec' : ∃ b, outU r = T i b := by have h := hout_spec r; rw [hqr] at h; exact h
    obtain ⟨b₀, hb₀⟩ := hspec'
    have hi_eq : Classical.choose hex = i := (hT_inj _ _ _ _ (hspec.symm.trans hb₀)).1
    dsimp only [outA]; rw [dif_pos hex, ← hi_eq]; exact hspec
  let block (r : Fin L) : List (Fin n) :=
    match q r with
    | Sum.inr x => [x.val]
    | Sum.inl i =>
      if r ∈ Along then [T i (inA r), T i (-(inA r + outA r)), T i (outA r)]
      else [T i (inA r), T i (outA r)]
  have hblock_ne : ∀ r, block r ≠ [] := by
    intro r; dsimp only [block]; cases q r
    · split_ifs <;> simp
    · simp
  have hblock_mem_spec : ∀ r x, x ∈ block r →
      match q r with | Sum.inl i => ∃ c, x = T i c | Sum.inr z => x = z.val := by
    intro r x hx; dsimp only [block] at hx
    cases hqr : q r with
    | inr z => rw [hqr] at hx; simp only [List.mem_singleton] at hx; exact hx
    | inl i =>
      rw [hqr] at hx
      split_ifs at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  have hblock_head : ∀ r, (block r).head (hblock_ne r) = inU r := by
    intro r
    cases hqr : q r with
    | inr z =>
      have hb : block r = [z.val] := by simp [block, hqr]
      have h := hin_spec r; rw [hqr] at h
      simp [hb, h]
    | inl i =>
      have ha := hinA_eq r i hqr
      by_cases hA : r ∈ Along
      · have hb : block r = [T i (inA r), T i (-(inA r + outA r)), T i (outA r)] := by simp [block, hqr, hA]
        simp [hb, ha.symm]
      · have hb : block r = [T i (inA r), T i (outA r)] := by simp [block, hqr, hA]
        simp [hb, ha.symm]
  have hblock_last : ∀ r, (block r).getLast (hblock_ne r) = outU r := by
    intro r
    cases hqr : q r with
    | inr z =>
      have hb : block r = [z.val] := by simp [block, hqr]
      have h := hout_spec r; rw [hqr] at h
      simp [hb, h]
    | inl i =>
      have hb_out := houtA_eq r i hqr
      by_cases hA : r ∈ Along
      · have hb : block r = [T i (inA r), T i (-(inA r + outA r)), T i (outA r)] := by simp [block, hqr, hA]
        simp [hb, hb_out.symm]
      · have hb : block r = [T i (inA r), T i (outA r)] := by simp [block, hqr, hA]
        simp [hb, hb_out.symm]
  have hT_adj_ne : ∀ i (a b : Fin 3), a ≠ b → G.Adj (T i a) (T i b) := by
    intro i a b hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact hT_adj i 0
    · exact (hT_adj i 2).symm
    · exact (hT_adj i 0).symm
    · exact absurd rfl hne
    · exact hT_adj i 1
    · exact hT_adj i 2
    · exact (hT_adj i 1).symm
    · exact absurd rfl hne
  have hblock_chain : ∀ r, (block r).IsChain G.Adj := by
    intro r; dsimp only [block]
    cases hqr : q r with
    | inr z => exact List.isChain_singleton _
    | inl i =>
      have hab : inA r ≠ outA r := hin_ne_out_tri r i (inA r) (outA r) hqr (hinA_eq r i hqr) (houtA_eq r i hqr)
      obtain ⟨h1, h2⟩ := fin3_third_ne (inA r) (outA r) hab
      split_ifs
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨hT_adj_ne i (inA r) (-(inA r + outA r)) h1, hT_adj_ne i (-(inA r + outA r)) (outA r) h2, List.isChain_singleton _⟩
      · rw [List.isChain_cons_cons]
        exact ⟨hT_adj_ne i (inA r) (outA r) hab, List.isChain_singleton _⟩
  have hblock_nodup : ∀ r, (block r).Nodup := by
    intro r; dsimp only [block]
    cases hqr : q r with
    | inr z => exact List.nodup_singleton _
    | inl i =>
      have hab : inA r ≠ outA r := hin_ne_out_tri r i (inA r) (outA r) hqr (hinA_eq r i hqr) (houtA_eq r i hqr)
      obtain ⟨h1, h2⟩ := fin3_third_ne (inA r) (outA r) hab
      split_ifs
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => h1 (hT_inj _ _ _ _ h).2, fun h => hab (hT_inj _ _ _ _ h).2⟩
        · simp only [List.mem_singleton]
          exact fun h => h2 (hT_inj _ _ _ _ h).2
      · rw [List.nodup_cons]
        exact ⟨by simp only [List.mem_singleton]; exact fun h => hab (hT_inj _ _ _ _ h).2, List.nodup_singleton _⟩
  have hblock_len : ∀ r, (block r).length =
      if (q r).isLeft then (if r ∈ Along then 3 else 2) else 1 := by
    intro r
    cases hqr : q r with
    | inl i => simp only [block, hqr, Sum.isLeft_inl, ↓reduceIte]; split_ifs <;> simp
    | inr z => simp [block, hqr]
  have hblock_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ → ∀ x ∈ block r₁, x ∉ block r₂ := fun r₁ r₂ hne x hx1 hx2 =>
    hmem_disj r₁ r₂ hne x x (hblock_mem_spec r₁ x hx1) (hblock_mem_spec r₂ x hx2) rfl
  obtain ⟨u, cyc, hcyc, hcyclen⟩ := cycle_of_block_ring G (by omega) block hblock_ne hblock_chain hblock_nodup
    hblock_disj (fun r => by rw [hblock_last, hblock_head]; exact hcross r)
  have hsum_eq : ∑ r : Fin L, (block r).length = 2 ^ (k + 1) := by
    have hsplit : ∑ r : Fin L, (block r).length =
        (∑ r ∈ A, if r ∈ Along then 3 else 2) + (∑ _r ∈ B, 1) := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hL' : (q r).isLeft = true := (mem_filter.mp hr).2
        simp [hblock_len r, hL']
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hR' : (q r).isRight = true := (mem_filter.mp hr).2
        have hL' : (q r).isLeft = false := by cases h : q r <;> simp [h] at hR' ⊢
        simp [hblock_len r, hL']
    rw [hsplit]
    have hsumA : ∑ r ∈ A, (if r ∈ Along then 3 else 2) = 2 * A.card + Along.card := by
      have h1 : ∑ r ∈ A, (if r ∈ Along then 3 else 2) =
          ∑ r ∈ A, (2 + if r ∈ Along then 1 else 0) :=
        Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter,
        show A.filter (· ∈ Along) = Along from Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAlong_sub)]
      simp [mul_comm]
    rw [hsumA, hAlong_card]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have h2L : 2 * L = 2 ^ (k + 1) := by rw [hL, pow_succ, mul_comm]
    omega
  exact hno ⟨k + 1, u, cyc, by omega, hcyc, hcyclen.trans hsum_eq⟩

/-- **THEOREM 4a (TRIANGLE-QUOTIENT 2-DEGENERACY):**
In any minimum-order counterexample `G`, the simple quotient graph on any vertex-disjoint packing
of degree-3 triangles is 2-degenerate (ruling out all triangle factors). -/
theorem triangle_quotient_two_degenerate {n t : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (T : Fin t → Fin 3 → Fin n)
    (hT_inj : ∀ i j a b, T i a = T j b → i = j ∧ a = b)
    (hT_adj : ∀ i (a : Fin 3), G.Adj (T i a) (T i (a + 1)))
    (hT_deg : ∀ i (a : Fin 3), G.degree (T i a) = 3)
    (S : Finset (Fin t)) (hSne : S.Nonempty) :
    ((packQuotient G T).induce (S : Set (Fin t))).minDegree < 3 := by
  let Q := packQuotient G T
  by_contra hge
  push Not at hge
  have ht_le : 3 * t ≤ n := by
    have hinj : Function.Injective (fun p : Fin t × Fin 3 => T p.1 p.2) := by
      intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq; obtain ⟨rfl, rfl⟩ := hT_inj i₁ i₂ a₁ a₂ heq; rfl
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [Fintype.card_prod, Fintype.card_fin] at hcard; omega
  have hSlt : Fintype.card S < n := by
    have h1 : S.card ≤ t := by simpa using Finset.card_le_univ S
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    simp only [Fintype.card_coe]; omega
  let M := Q.induce (S : Set (Fin t))
  let e := (Fintype.equivFin S).symm
  let M' := M.comap e
  let iso : M' ≃g M := SimpleGraph.Iso.comap e M
  have hM'min : 3 ≤ M'.minDegree := hge.trans iso.minDegree_eq.ge
  obtain ⟨k, w₀, cM, hk, hcM, hlenM⟩ := hasPow2Cycle_of_iso iso (hminimal M' hSlt hM'min)
  let c : Q.Walk w₀.val w₀.val := cM.map ⟨Subtype.val, fun h => h⟩
  have hc : c.IsCycle := hcM.map Subtype.val_injective
  have hlen : c.length = 2 ^ k := by simpa [c] using hlenM
  obtain ⟨L, hLnz, q, hLq, _, hq_inj, hq_adj⟩ := cycle_to_fin_ring c hc
  exact triangle_quotient_lift G hno T hT_inj hT_adj hT_deg ∅ (fun _ h => absurd h (notMem_empty _))
    hk (hLq.trans hlen) (fun r => Sum.inl (q r)) (fun _ _ h => hq_inj (Sum.inl.inj h))
    (fun r => hq_adj r) (by simp)

/-- **THEOREM 4b (TRIANGLE-DOMINATED BAN):**
In any minimum-order counterexample `G`, NO nonempty vertex-disjoint packing of degree-3 triangles
can leave an independent complement! -/
theorem no_triangle_dominating {n t : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (ht : 0 < t) (T : Fin t → Fin 3 → Fin n)
    (hT_inj : ∀ i j a b, T i a = T j b → i = j ∧ a = b)
    (hT_adj : ∀ i (a : Fin 3), G.Adj (T i a) (T i (a + 1)))
    (hT_deg : ∀ i (a : Fin 3), G.degree (T i a) = 3)
    (I : Finset (Fin n))
    (hI_part : ∀ v : Fin n, v ∈ I ↔ ∀ i a, v ≠ T i a)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : False := by
  have hT_adj_ne : ∀ i (a b : Fin 3), a ≠ b → G.Adj (T i a) (T i b) := by
    intro i a b hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact hT_adj i 0
    · exact (hT_adj i 2).symm
    · exact (hT_adj i 0).symm
    · exact absurd rfl hne
    · exact hT_adj i 1
    · exact hT_adj i 2
    · exact (hT_adj i 1).symm
    · exact absurd rfl hne
  have hno_two_in_tri : ∀ x i (a b : Fin 3), (∀ c, x ≠ T i c) → G.Adj x (T i a) → G.Adj x (T i b) → a = b := by
    intro x i a b hx ha hb
    by_contra hab
    obtain ⟨hca, hcb⟩ := fin3_third_ne a b hab
    exact no_c4 G hno (hx (-(a + b))) (fun h => hab (hT_inj i i a b h).2)
      ha (hT_adj_ne i a (-(a + b)) hca) (hT_adj_ne i (-(a + b)) b hcb) hb.symm
  have hno_two_between_tri : ∀ i j (a₁ a₂ b₁ b₂ : Fin 3), i ≠ j →
      G.Adj (T i a₁) (T j b₁) → G.Adj (T i a₂) (T j b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro i j a₁ a₂ b₁ b₂ hij h1 h2
    by_cases ha : a₁ = a₂
    · subst ha
      exact ⟨rfl, hno_two_in_tri (T i a₁) j b₁ b₂ (fun c h => hij (hT_inj i j a₁ c h).1) h1 h2⟩
    · by_cases hb : b₁ = b₂
      · subst hb
        exact ⟨hno_two_in_tri (T j b₁) i a₁ a₂ (fun c h => hij.symm (hT_inj j i b₁ c h).1) h1.symm h2.symm, rfl⟩
      · exfalso
        exact no_c4 G hno (fun h => hij (hT_inj i j a₁ b₂ h).1) (fun h => hij.symm (hT_inj j i b₁ a₂ h).1)
          h1 (hT_adj_ne j b₁ b₂ hb) h2.symm (hT_adj_ne i a₂ a₁ (Ne.symm ha))
  let Q := triMixedQuotient G T I
  let qmap (v : Fin n) : Fin t ⊕ I :=
    if hv : v ∈ I then Sum.inr ⟨v, hv⟩
    else Sum.inl (Classical.choose (by have := (hI_part v).not.mp hv; push Not at this; exact this))
  have hW_ne : Nonempty (Fin t ⊕ I) := ⟨Sum.inl ⟨0, ht⟩⟩
  have hQmin : 3 ≤ Q.minDegree := by
    apply Q.le_minDegree_of_forall_le_degree 3
    intro w
    rw [← Q.card_neighborFinset_eq_degree w]
    cases w with
    | inr x =>
      have hcard : (G.neighborFinset x.val).card ≤ (Q.neighborFinset (Sum.inr x)).card := by
        refine Finset.card_le_card_of_injOn qmap ?_ ?_
        · intro y hy; rw [mem_coe, mem_neighborFinset] at hy ⊢
          by_cases hyI : y ∈ I
          · exact False.elim (hI_indep x.val x.property y hyI hy)
          · obtain ⟨b, hb⟩ := Classical.choose_spec (by have := (hI_part y).not.mp hyI; push Not at this; exact this)
            simp only [qmap, dif_neg hyI]; exact ⟨b, hb ▸ hy⟩
        · intro y₁ hy₁ y₂ hy₂ heq; rw [mem_coe, mem_neighborFinset] at hy₁ hy₂
          have h1n : y₁ ∉ I := fun h => hI_indep x.val x.property y₁ h hy₁
          have h2n : y₂ ∉ I := fun h => hI_indep x.val x.property y₂ h hy₂
          simp only [qmap, dif_neg h1n, dif_neg h2n, Sum.inl.injEq] at heq
          obtain ⟨b₁, hb₁⟩ := Classical.choose_spec (by have := (hI_part y₁).not.mp h1n; push Not at this; exact this)
          obtain ⟨b₂, hb₂⟩ := Classical.choose_spec (by have := (hI_part y₂).not.mp h2n; push Not at this; exact this)
          rw [← heq] at hb₂
          have hbeq : b₁ = b₂ := hno_two_in_tri x.val _ b₁ b₂ (fun c => (hI_part x.val).mp x.property _ c)
            (hb₁ ▸ hy₁) (hb₂ ▸ hy₂)
          rw [hb₁, hb₂, hbeq]
      rw [G.card_neighborFinset_eq_degree x.val] at hcard
      exact (hmin.trans (G.minDegree_le_degree x.val)).trans hcard
    | inl i =>
      have hout_ex : ∀ a : Fin 3, ∃ y : Fin n, G.Adj (T i a) y ∧ ∀ c : Fin 3, y ≠ T i c := by
        intro a
        have hpos : 0 < ((G.neighborFinset (T i a)) \ {T i (a + 1), T i (a - 1)}).card := by
          have hsub : ({T i (a + 1), T i (a - 1)} : Finset (Fin n)) ⊆ G.neighborFinset (T i a) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz; rw [mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact hT_adj i a
            · have := (hT_adj i (a - 1)).symm; rwa [sub_add_cancel] at this
          have ha_ne : a + 1 ≠ a - 1 := fin3_add_one_ne_sub_one a
          have h2 : ({T i (a + 1), T i (a - 1)} : Finset (Fin n)).card = 2 :=
            card_pair (fun h => ha_ne (hT_inj i i _ _ h).2)
          rw [card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hT_deg i a, h2]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        rw [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton] at hy
        refine ⟨y, hy.1, fun c hc => ?_⟩
        subst hc
        have hne_a : c ≠ a := fun h => hy.1.ne.symm (congrArg (T i) h)
        have hcases : c = a + 1 ∨ c = a - 1 := fin3_ne_cases a c hne_a
        exact hy.2 (hcases.imp (congrArg (T i)) (congrArg (T i)))
      let f : Fin 3 → Fin t ⊕ I := fun a => qmap (Classical.choose (hout_ex a))
      have hcard : (Finset.univ : Finset (Fin 3)).card ≤ (Q.neighborFinset (Sum.inl i)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro a _; rw [mem_coe, mem_neighborFinset]
          let y := Classical.choose (hout_ex a)
          have hy := Classical.choose_spec (hout_ex a)
          change Q.Adj (Sum.inl i) (qmap y)
          by_cases hyI : y ∈ I
          · simp only [qmap, dif_pos hyI]; exact ⟨a, hy.1⟩
          · obtain ⟨b, hb⟩ := Classical.choose_spec (by have := (hI_part y).not.mp hyI; push Not at this; exact this)
            simp only [qmap, dif_neg hyI]
            exact ⟨fun heq => hy.2 b (hb.trans (congrArg (fun j => T j b) heq.symm)), a, b, hb ▸ hy.1⟩
        · intro a₁ _ a₂ _ heq
          let y₁ := Classical.choose (hout_ex a₁)
          let y₂ := Classical.choose (hout_ex a₂)
          have hy₁ := Classical.choose_spec (hout_ex a₁)
          have hy₂ := Classical.choose_spec (hout_ex a₂)
          change qmap y₁ = qmap y₂ at heq
          by_cases h1 : y₁ ∈ I <;> by_cases h2 : y₂ ∈ I
          · simp only [qmap, dif_pos h1, dif_pos h2, Sum.inr.injEq, Subtype.mk.injEq] at heq
            exact hno_two_in_tri y₁ i a₁ a₂ (fun c => hy₁.2 c) hy₁.1.symm (heq ▸ hy₂.1.symm)
          · simp only [qmap, dif_pos h1, dif_neg h2] at heq; exact absurd heq (by simp)
          · simp only [qmap, dif_neg h1, dif_pos h2] at heq; exact absurd heq (by simp)
          · simp only [qmap, dif_neg h1, dif_neg h2, Sum.inl.injEq] at heq
            obtain ⟨b₁, hb₁⟩ := Classical.choose_spec (by have := (hI_part y₁).not.mp h1; push Not at this; exact this)
            obtain ⟨b₂, hb₂⟩ := Classical.choose_spec (by have := (hI_part y₂).not.mp h2; push Not at this; exact this)
            rw [← heq] at hb₂
            have hij : i ≠ Classical.choose (by have := (hI_part y₁).not.mp h1; push Not at this; exact this) :=
              fun h => hy₁.2 b₁ (hb₁.trans (congrArg (fun j => T j b₁) h.symm))
            exact (hno_two_between_tri i _ a₁ a₂ b₁ b₂ hij (hb₁ ▸ hy₁.1) (hb₂ ▸ hy₂.1)).1
      simpa using hcard
  have hWcard : Fintype.card (Fin t ⊕ I) < n := by
    let Tset : Finset (Fin n) := Finset.univ.image (fun p : Fin t × Fin 3 => T p.1 p.2)
    have hTcard : Tset.card = 3 * t := by
      rw [card_image_of_injective]
      · simp [mul_comm]
      · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h; obtain ⟨rfl, rfl⟩ := hT_inj i₁ i₂ a₁ a₂ h; rfl
    have hdisjIT : Disjoint I Tset := by
      rw [Finset.disjoint_left]; intro v hvI hvT
      rw [mem_image] at hvT; obtain ⟨⟨i, a⟩, _, rfl⟩ := hvT
      exact (hI_part _).mp hvI i a rfl
    have hpart : I.card + 3 * t = n := by
      have hu : I ∪ Tset = Finset.univ := by
        ext v; simp only [mem_union, mem_univ, iff_true]
        by_cases hv : v ∈ I
        · exact Or.inl hv
        · right; have h := (hI_part v).not.mp hv; push Not at h
          obtain ⟨i, a, rfl⟩ := h; exact mem_image.mpr ⟨(i, a), mem_univ _, rfl⟩
      rw [← hTcard, ← Finset.card_union_of_disjoint hdisjIT, hu, card_univ, Fintype.card_fin]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega
  let e := (Fintype.equivFin (Fin t ⊕ I)).symm
  let Q' := Q.comap e
  let iso : Q' ≃g Q := SimpleGraph.Iso.comap e Q
  have hQ'min : 3 ≤ Q'.minDegree := hQmin.trans iso.minDegree_eq.ge
  obtain ⟨k, w₀, c, hk, hc, hlen⟩ := hasPow2Cycle_of_iso iso (hminimal Q' hWcard hQ'min)
  obtain ⟨L, hLnz, q, hLq, _, hq_inj, hq_adj⟩ := cycle_to_fin_ring c hc
  have hcount : (Finset.univ.filter (fun r : Fin L => (q r).isRight)).card ≤
                (Finset.univ.filter (fun r : Fin L => (q r).isLeft)).card := by
    refine Finset.card_le_card_of_injOn (fun r : Fin L => r + 1) ?_ ?_
    · intro r hr
      rw [mem_coe, mem_filter] at hr ⊢
      refine ⟨mem_univ _, ?_⟩
      have hadj := hq_adj r
      cases h1 : q r with
      | inl i => simp [h1] at hr
      | inr x =>
        cases h2 : q (r + 1) with
        | inl j => simp
        | inr y => rw [h1, h2] at hadj; exact False.elim (hI_indep x.val x.property y.val y.property hadj)
    · intro r₁ _ r₂ _ h; exact add_right_cancel h
  exact triangle_quotient_lift G hno T hT_inj hT_adj hT_deg I
    (fun x hx => (hI_part x).mp hx) hk (hLq.trans hlen) q hq_inj hq_adj hcount

/- 5. Closed-Neighborhood Contraction (`G / N[v]`): Non-Triangle Vertices on `C_{2^k + 2}` -/

private def closedNbrQuotient {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph (Option {x : Fin n // x ∉ insert v (G.neighborFinset v)}) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x.val y.val
    | none, some x => ∃ y, G.Adj v y ∧ G.Adj y x.val
    | some x, none => ∃ y, G.Adj v y ∧ G.Adj y x.val
    | none, none => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

private lemma closedNbr_lift_avoid {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    {a b : Option {x : Fin n // x ∉ insert v (G.neighborFinset v)}}
    (q : (closedNbrQuotient G v).Walk a b) (hnot : none ∉ q.support) :
    ∃ (qG : G.Walk (Option.elim' v Subtype.val a) (Option.elim' v Subtype.val b)),
      qG.length = q.length ∧ qG.support = q.support.map (Option.elim' v Subtype.val) := by
  induction q with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y z hxy q ih =>
    have hxne : x ≠ none := fun h => hnot (by simp [Walk.support_cons, h])
    have hnot' : none ∉ q.support := fun h => hnot (by simp [Walk.support_cons, h])
    have hyne : y ≠ none := fun h => hnot' (h ▸ Walk.start_mem_support q)
    cases x with
    | none => exact absurd rfl hxne
    | some x' =>
      cases y with
      | none => exact absurd rfl hyne
      | some y' =>
        have hxy' : G.Adj (Option.elim' v Subtype.val (some x')) (Option.elim' v Subtype.val (some y')) := hxy
        obtain ⟨qG, hql, hqs⟩ := ih hnot'
        exact ⟨Walk.cons hxy' qG, by rw [Walk.length_cons, Walk.length_cons, hql],
          by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hqs]⟩

/-- **THEOREM 5 (NON-TRIANGLE VERTEX ON `C_{2^k + 2}`):**
In any minimum-order counterexample `G` to `Erdos64.erdos_64`, every vertex `v` not in any triangle
lies on a simple cycle of length `2^k + 2` (`k ≥ 2`). -/
theorem non_triangle_vertex_on_pow2_plus_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hmin : 3 ≤ G.minDegree) (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (v : Fin n) (hnotri : ∀ y₁ y₂, G.Adj v y₁ → G.Adj v y₂ → ¬ G.Adj y₁ y₂) :
    ∃ (k : ℕ) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 2 := by
  let S : Finset (Fin n) := insert v (G.neighborFinset v)
  let Q := closedNbrQuotient G v
  have hW_ne : Nonempty (Option {x : Fin n // x ∉ S}) := ⟨none⟩
  have hQmin : 3 ≤ Q.minDegree := by
    apply Q.le_minDegree_of_forall_le_degree 3
    intro w
    rw [← Q.card_neighborFinset_eq_degree w]
    cases w with
    | some x =>
      have hxne : x.val ≠ v := fun h => x.property (by simp [h])
      have hxnadj : ¬ G.Adj v x.val := fun h => x.property (mem_insert_of_mem ((G.mem_neighborFinset v x.val).mpr h))
      let proj : Fin n → Option {z : Fin n // z ∉ S} := fun y => if hy : y ∈ S then none else some ⟨y, hy⟩
      have hcard : (G.neighborFinset x.val).card ≤ (Q.neighborFinset (some x)).card := by
        refine Finset.card_le_card_of_injOn proj ?_ ?_
        · intro y hy; rw [mem_coe, mem_neighborFinset] at hy ⊢
          by_cases hyS : y ∈ S
          · simp only [proj, dif_pos hyS]
            have hyv : y ≠ v := fun h => hxnadj (h ▸ hy.symm)
            have hvy : G.Adj v y := by
              rw [mem_insert, mem_neighborFinset] at hyS
              exact hyS.resolve_left hyv
            exact ⟨y, hvy, hy.symm⟩
          · simp only [proj, dif_neg hyS]; exact hy
        · intro y₁ hy₁ y₂ hy₂ heq; rw [mem_coe, mem_neighborFinset] at hy₁ hy₂
          by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S
          · by_contra hne
            have hv1 : y₁ ≠ v := fun h => hxnadj (h ▸ hy₁.symm)
            have hv2 : y₂ ≠ v := fun h => hxnadj (h ▸ hy₂.symm)
            have hvy1 : G.Adj v y₁ := (G.mem_neighborFinset v y₁).mp ((mem_insert.mp h1).resolve_left hv1)
            have hvy2 : G.Adj v y₂ := (G.mem_neighborFinset v y₂).mp ((mem_insert.mp h2).resolve_left hv2)
            exact no_c4 G hno hxne.symm hne hvy1 hy₁.symm hy₂ hvy2.symm
          · simp only [proj, dif_pos h1, dif_neg h2] at heq; exact absurd heq (by simp)
          · simp only [proj, dif_neg h1, dif_pos h2] at heq; exact absurd heq (by simp)
          · simp only [proj, dif_neg h1, dif_neg h2, Option.some.injEq, Subtype.mk.injEq] at heq; exact heq
      rw [G.card_neighborFinset_eq_degree x.val] at hcard
      exact (hmin.trans (G.minDegree_le_degree x.val)).trans hcard
    | none =>
      have hout_ex : ∀ y ∈ G.neighborFinset v, ∃ x : Fin n, x ∉ S ∧ G.Adj y x := by
        intro y hy
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
        have hdeg : 3 ≤ (G.neighborFinset y).card := by
          rw [G.card_neighborFinset_eq_degree y]; exact hmin.trans (G.minDegree_le_degree y)
        have hpos : 0 < ((G.neighborFinset y).erase v).card := by
          rw [card_erase_of_mem ((G.mem_neighborFinset y v).mpr hvy.symm)]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [mem_erase, mem_neighborFinset] at hx
        refine ⟨x, fun hxS => ?_, hx.2⟩
        rw [mem_insert, mem_neighborFinset] at hxS
        rcases hxS with hxv | hvx
        · exact hx.1 hxv
        · exact hnotri y x hvy hvx hx.2
      let f : Fin n → Option {z : Fin n // z ∉ S} := fun y =>
        if hy : y ∈ G.neighborFinset v then
          some ⟨Classical.choose (hout_ex y hy), (Classical.choose_spec (hout_ex y hy)).1⟩
        else none
      have hcard : (G.neighborFinset v).card ≤ (Q.neighborFinset none).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro y hy; rw [mem_coe] at hy; rw [mem_coe, mem_neighborFinset]
          simp only [f, dif_pos hy]
          exact ⟨y, (G.mem_neighborFinset v y).mp hy, (Classical.choose_spec (hout_ex y hy)).2⟩
        · intro y₁ hy₁ y₂ hy₂ heq; rw [mem_coe] at hy₁ hy₂
          simp only [f, dif_pos hy₁, dif_pos hy₂, Option.some.injEq, Subtype.mk.injEq] at heq
          by_contra hne
          let x := Classical.choose (hout_ex y₁ hy₁)
          have hx1 := Classical.choose_spec (hout_ex y₁ hy₁)
          have hx2 := Classical.choose_spec (hout_ex y₂ hy₂)
          have hxv : v ≠ x := fun h => by
            dsimp only [x] at h; rw [← h] at hx1; exact hx1.1 (mem_insert_self v _)
          exact no_c4 G hno hxv hne ((G.mem_neighborFinset v y₁).mp hy₁) hx1.2
            (heq ▸ hx2.2).symm ((G.mem_neighborFinset v y₂).mp hy₂).symm
      rw [G.card_neighborFinset_eq_degree v] at hcard
      exact (hmin.trans (G.minDegree_le_degree v)).trans hcard
  have hWcard : Fintype.card (Option {x : Fin n // x ∉ S}) < n := by
    have hScard : S.card = G.degree v + 1 := by
      rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree v]
    have hdeg3 : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
    have hcomp : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
      have h1 : Fintype.card {x : Fin n // x ∉ S} = (Finset.univ \ S).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
    rw [Fintype.card_option, hcomp]; omega
  let e := (Fintype.equivFin (Option {x : Fin n // x ∉ S})).symm
  let Q' := Q.comap e
  let iso : Q' ≃g Q := SimpleGraph.Iso.comap e Q
  have hQ'min : 3 ≤ Q'.minDegree := hQmin.trans iso.minDegree_eq.ge
  obtain ⟨k, w₀, c, hk, hc, hlen⟩ := hasPow2Cycle_of_iso iso (hminimal Q' hWcard hQ'min)
  have h4le : 4 ≤ 2 ^ k := pow2_ge_four hk
  by_cases hnone : none ∈ c.support
  · let c' := c.rotate none hnone
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hnone).mpr hc
    have hc'_len : c'.length = 2 ^ k := by simp [c', hlen]
    cases hce : c' with
    | nil => exact absurd hce hc'.ne_nil
    | @cons _ b₁ _ hadj₁ rest =>
      have hrest_len : rest.length = 2 ^ k - 1 := by
        rw [hce, Walk.length_cons] at hc'_len; omega
      have htail_nodup : rest.support.Nodup := by
        have hnd := hc'.support_nodup
        rw [hce, Walk.support_cons, List.tail_cons] at hnd
        exact hnd
      cases hre : rest.reverse with
      | nil =>
        have h0 : rest.length = 0 := by have := congrArg Walk.length hre; simpa using this
        omega
      | @cons _ b₂ _ hadj₂ mid_rev =>
        let mid : Q.Walk b₁ b₂ := mid_rev.reverse
        have hmid_len : mid.length = 2 ^ k - 2 := by
          have h1 := congrArg Walk.length hre
          simp only [Walk.length_reverse, Walk.length_cons] at h1
          simp only [mid, Walk.length_reverse]; omega
        have hsupp_eq : rest.support = mid.support ++ [none] := by
          have h1 := congrArg Walk.support hre
          rw [Walk.support_reverse, Walk.support_cons] at h1
          have h2 := congrArg List.reverse h1
          simp only [List.reverse_reverse, List.reverse_cons] at h2
          rwa [← Walk.support_reverse] at h2
        rw [hsupp_eq, List.nodup_append] at htail_nodup
        have hmid_nodup : mid.support.Nodup := htail_nodup.1
        have hnone_not_mid : none ∉ mid.support := fun hm =>
          htail_nodup.2.2 none hm none (by simp) rfl
        cases b₁ with
        | none => exact False.elim hadj₁
        | some x₁ =>
          cases b₂ with
          | none => exact False.elim hadj₂
          | some x₂ =>
            obtain ⟨y₁, hvy1, hy1x1⟩ := hadj₁
            obtain ⟨y₂, hvy2, hy2x2⟩ := hadj₂
            obtain ⟨midG0, hmidG0_len, hmidG0_supp⟩ := closedNbr_lift_avoid G v mid hnone_not_mid
            let midG : G.Walk x₁.val x₂.val := midG0.copy rfl rfl
            have hmidG_len : midG.length = mid.length := (Walk.length_copy midG0 rfl rfl).trans hmidG0_len
            have hmidG_supp : midG.support = mid.support.map (Option.elim' v Subtype.val) :=
              (Walk.support_copy midG0 rfl rfl).trans hmidG0_supp
            have hmidG_nodup : midG.support.Nodup := by
              rw [hmidG_supp, List.nodup_map_iff_inj_on hmid_nodup]
              intro a ha b hb heq
              cases a with
              | none => exact absurd ha hnone_not_mid
              | some a' =>
                cases b with
                | none => exact absurd hb hnone_not_mid
                | some b' => exact congrArg some (Subtype.ext heq)
            have hnotS_midG : ∀ z ∈ midG.support, z ∉ S := by
              intro z hz; rw [hmidG_supp, List.mem_map] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              cases w with
              | none => exact absurd hw hnone_not_mid
              | some w' => exact w'.property
            have hv_not : v ∉ midG.support := fun hm => hnotS_midG v hm (mem_insert_self v _)
            have hy1_not : y₁ ∉ midG.support := fun hm =>
              hnotS_midG y₁ hm (mem_insert_of_mem ((G.mem_neighborFinset v y₁).mpr hvy1))
            have hy2_not : y₂ ∉ midG.support := fun hm =>
              hnotS_midG y₂ hm (mem_insert_of_mem ((G.mem_neighborFinset v y₂).mpr hvy2))
            have hy12 : y₁ ≠ y₂ := by
              intro heq; subst heq
              let cyc0 : G.Walk y₁ y₁ := Walk.cons hy1x1 (midG.append (Walk.cons hy2x2.symm Walk.nil))
              have hcyc0_len : cyc0.length = 2 ^ k := by
                simp only [cyc0, Walk.length_cons, Walk.length_append, Walk.length_nil, hmidG_len, hmid_len]; omega
              have hcyc0_isCyc : cyc0.IsCycle := by
                rw [Walk.isCycle_iff_isPath_tail_and_le_length]
                refine ⟨?_, by omega⟩
                rw [Walk.isPath_def, Walk.support_tail_of_not_nil cyc0 Walk.not_nil_cons]
                simp only [cyc0, Walk.support_cons, List.tail_cons]
                have hsupp : (midG.append (Walk.cons hy2x2.symm Walk.nil)).support = midG.support ++ [y₁] := by
                  rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
                rw [hsupp, List.nodup_append]
                exact ⟨hmidG_nodup, List.nodup_singleton y₁, fun a ha b hb h => by
                  rw [List.mem_singleton] at hb; subst hb; subst h; exact hy1_not ha⟩
              exact hno ⟨k, y₁, cyc0, hk, hcyc0_isCyc, hcyc0_len⟩
            let cyc : G.Walk v v :=
              Walk.cons hvy1 (Walk.cons hy1x1 (midG.append (Walk.cons hy2x2.symm (Walk.cons hvy2.symm Walk.nil))))
            have hcyc_len : cyc.length = 2 ^ k + 2 := by
              simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_nil, hmidG_len, hmid_len]; omega
            refine ⟨k, cyc, hk, ?_, hcyc_len⟩
            rw [Walk.isCycle_iff_isPath_tail_and_le_length]
            refine ⟨?_, by omega⟩
            rw [Walk.isPath_def, Walk.support_tail_of_not_nil cyc Walk.not_nil_cons]
            simp only [cyc, Walk.support_cons, List.tail_cons]
            have hsupp : (midG.append (Walk.cons hy2x2.symm (Walk.cons hvy2.symm Walk.nil))).support =
                midG.support ++ [y₂, v] := by
              rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_nil, List.tail_cons]
            rw [hsupp, List.nodup_cons, List.nodup_append]
            refine ⟨fun hmem => by
              rw [List.mem_append, List.mem_cons, List.mem_singleton] at hmem
              rcases hmem with hm | h12 | h1v
              · exact hy1_not hm
              · exact hy12 h12
              · exact hvy1.ne.symm h1v,
              hmidG_nodup, ?_, fun a ha b hb heq => by
              subst heq
              rw [List.mem_cons, List.mem_singleton] at hb
              rcases hb with rfl | rfl
              · exact hy2_not ha
              · exact hv_not ha⟩
            rw [List.nodup_cons]
            exact ⟨by simp [hvy2.ne.symm], List.nodup_singleton v⟩
  · exfalso
    obtain ⟨cG, hcG_len, hcG_supp⟩ := closedNbr_lift_avoid G v c hnone
    have hcG_cyc : cG.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by omega⟩
      rw [Walk.isPath_def]
      have htail_supp : cG.tail.support = cG.support.tail := by
        cases hc_ne : cG with
        | nil => exfalso; have := hcG_len.trans hlen; rw [hc_ne, Walk.length_nil] at this; omega
        | cons _ _ => exact Walk.support_tail_of_not_nil _ Walk.not_nil_cons
      rw [htail_supp, hcG_supp, ← List.map_tail, List.nodup_map_iff_inj_on hc.support_nodup]
      intro a ha b hb heq
      have ha' : a ∈ c.support := List.mem_of_mem_tail ha
      have hb' : b ∈ c.support := List.mem_of_mem_tail hb
      cases a with
      | none => exact absurd ha' hnone
      | some a' =>
        cases b with
        | none => exact absurd hb' hnone
        | some b' => exact congrArg some (Subtype.ext heq)
    exact hno ⟨k, Option.elim' v Subtype.val w₀, cG, hk, hcG_cyc, hcG_len.trans hlen⟩

private lemma two_deg_of_pack_lt_three {n t r : ℕ} (G : SimpleGraph (Fin n))
    (P : Fin t → Fin r → Fin n) (S : Finset (Fin t)) (hSne : S.Nonempty)
    (hlt : ((packQuotient G P).induce (S : Set (Fin t))).minDegree < 3) :
    ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (P i a) (P j b))).card ≤ 2 := by
  let M := (packQuotient G P).induce (S : Set (Fin t))
  have : Nonempty S := hSne.to_subtype
  obtain ⟨⟨i, hiS⟩, hdeg⟩ := M.exists_minimal_degree_vertex
  refine ⟨i, hiS, ?_⟩
  have hle : (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (P i a) (P j b))).card ≤
      (M.neighborFinset ⟨i, hiS⟩).card := by
    refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ S then ⟨j, hj⟩ else ⟨i, hiS⟩) ?_ ?_
    · intro j hj; rw [mem_coe, mem_filter] at hj; rw [mem_coe, mem_neighborFinset]
      simp only [dif_pos hj.1]; exact ⟨hj.2.1.symm, hj.2.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_coe, mem_filter] at hj₁ hj₂
      simp only [dif_pos hj₁.1, dif_pos hj₂.1, Subtype.mk.injEq] at heq; exact heq
  have hlt' : M.minDegree < 3 := hlt
  rw [M.card_neighborFinset_eq_degree, ← hdeg] at hle
  omega

theorem pentagon_quotient_deg_le_two {n t : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (P : Fin t → Fin 5 → Fin n)
    (hP_inj : ∀ i j a b, P i a = P j b → i = j ∧ a = b)
    (hP_adj : ∀ i (a : Fin 5), G.Adj (P i a) (P i (a + 1)))
    (hP_deg : ∀ i (a : Fin 5), G.degree (P i a) = 3)
    (S : Finset (Fin t)) (hSne : S.Nonempty) :
    ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (P i a) (P j b))).card ≤ 2 :=
  two_deg_of_pack_lt_three G P S hSne
    (pentagon_quotient_two_degenerate G hno hminimal P hP_inj hP_adj hP_deg S hSne)

theorem triangle_quotient_deg_le_two {n t : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ HasPow2Cycle G)
    (hminimal : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), m < n → 3 ≤ H.minDegree → HasPow2Cycle H)
    (T : Fin t → Fin 3 → Fin n)
    (hT_inj : ∀ i j a b, T i a = T j b → i = j ∧ a = b)
    (hT_adj : ∀ i (a : Fin 3), G.Adj (T i a) (T i (a + 1)))
    (hT_deg : ∀ i (a : Fin 3), G.degree (T i a) = 3)
    (S : Finset (Fin t)) (hSne : S.Nonempty) :
    ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (T i a) (T j b))).card ≤ 2 :=
  two_deg_of_pack_lt_three G T S hSne
    (triangle_quotient_two_degenerate G hno hminimal T hT_inj hT_adj hT_deg S hSne)

end E64QuotientPaths
end

section
open SimpleGraph Finset
open scoped Classical

namespace E64R6Glue

private lemma classical_minDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (h : 3 ≤ G.minDegree) :
    (letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _; 3 ≤ G.minDegree) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  cases hd
  exact h

theorem min_counterexample_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (hbad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      3 ≤ H.minDegree ∧
      (¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∧
      (∀ {m : ℕ} (J : SimpleGraph (Fin m)), m < n → 3 ≤ J.minDegree →
        ∃ (k : ℕ) (v : Fin m) (c : J.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) := by
  let e := (Fintype.equivFin V).symm
  let H0 := G.comap e
  let iso : H0 ≃g G := SimpleGraph.Iso.comap e G
  have hex : ∃ n : ℕ, ∃ H : SimpleGraph (Fin n), 3 ≤ H.minDegree ∧
      ¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    refine ⟨Fintype.card V, H0, classical_minDegree_le H0 (hmin.trans iso.minDegree_eq.ge), ?_⟩
    rintro ⟨k, v, c, hk, hc, hlen⟩
    exact hbad ⟨k, iso v, c.map iso.toHom, hk, hc.map iso.injective, by simpa using hlen⟩
  let n := Nat.find hex
  obtain ⟨H, hHmin, hHno⟩ := Nat.find_spec hex
  refine ⟨n, H, hHmin, hHno, fun {m} J hm hJmin => ?_⟩
  by_contra hJno
  exact Nat.find_min hex hm ⟨J, hJmin, hJno⟩

end E64R6Glue
end

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos64_erdos_64_R6

/-- Girth ≥ 6 minimal counterexamples: strict Hall expansion, power-of-2 paths between all
distance-≥3 pairs, every edge on a `C_{2^k + 1}`, and every vertex on a `C_{2^k + 2}`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) →
    (∀ X : Finset (Fin n), X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) →
      X.card < (X.biUnion (fun x => G.neighborFinset x)).card) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v) →
      ∃ (k : ℕ) (p : G.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ u v, G.Adj u v →
      ∃ (k : ℕ) (c : G.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges) →
    (∀ v, ∃ (k : ℕ) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 2) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Girth ∈ {3, 5} minimal counterexamples: strict Hall expansion, power-of-2 distance paths,
non-triangle edges on `C_{2^k + 1}`, 2-degenerate simple quotients on degree-3 pentagon and
triangle packings, and no triangle-dominated complement. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    ((∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨
     (∃ a b c d e, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) →
    (∀ X : Finset (Fin n), X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) →
      X.card < (X.biUnion (fun x => G.neighborFinset x)).card) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v) →
      ∃ (k : ℕ) (p : G.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ u v, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v) →
      ∃ (k : ℕ) (c : G.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges) →
    (∀ (t : ℕ) (P : Fin t → Fin 5 → Fin n),
      (∀ i j a b, P i a = P j b → i = j ∧ a = b) →
      (∀ i a, G.Adj (P i a) (P i (a + 1))) →
      (∀ i a, G.degree (P i a) = 3) →
      ∀ S : Finset (Fin t), S.Nonempty →
        ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (P i a) (P j b))).card ≤ 2) →
    (∀ (t : ℕ) (T : Fin t → Fin 3 → Fin n),
      (∀ i j a b, T i a = T j b → i = j ∧ a = b) →
      (∀ i a, G.Adj (T i a) (T i (a + 1))) →
      (∀ i a, G.degree (T i a) = 3) →
      (∀ S : Finset (Fin t), S.Nonempty →
        ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, G.Adj (T i a) (T j b))).card ≤ 2) ∧
      (0 < t → ∃ u v, G.Adj u v ∧ (∀ i a, u ≠ T i a) ∧ (∀ i a, v ≠ T i a))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro hGirth6 hShortOdd V G instF instD hmin
  by_contra hbad
  obtain ⟨n, H, hHmin, hHno, hminimal⟩ := E64R6Glue.min_counterexample_exists G hmin hbad
  have hHall : ∀ X : Finset (Fin n), X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) →
      X.card < (X.biUnion (fun x => H.neighborFinset x)).card :=
    E64StrictHall.strict_hall_expansion H hHmin hHno hminimal
  have hDist3 : ∀ u v, u ≠ v → ¬ H.Adj u v → Disjoint (H.neighborFinset u) (H.neighborFinset v) →
      ∃ (k : ℕ) (p : H.Walk u v), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k :=
    E64QuotientPaths.pow2_dist_ge_three H hHmin hHno hminimal
  have hEdge : ∀ u v, H.Adj u v → Disjoint (H.neighborFinset u) (H.neighborFinset v) →
      ∃ (k : ℕ) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges :=
    E64QuotientPaths.non_triangle_edge_on_pow2_plus_one H hHmin hHno hminimal
  have hPentPack : ∀ (t : ℕ) (P : Fin t → Fin 5 → Fin n),
      (∀ i j a b, P i a = P j b → i = j ∧ a = b) →
      (∀ i a, H.Adj (P i a) (P i (a + 1))) →
      (∀ i a, H.degree (P i a) = 3) →
      ∀ S : Finset (Fin t), S.Nonempty →
        ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, H.Adj (P i a) (P j b))).card ≤ 2 := by
    intro t P hP_inj hP_adj hP_deg S hSne
    obtain ⟨i, hiS, hcard⟩ :=
      E64QuotientPaths.pentagon_quotient_deg_le_two H hHno hminimal P hP_inj hP_adj hP_deg S hSne
    exact ⟨i, hiS, by convert hcard using 2⟩
  have hTriPack : ∀ (t : ℕ) (T : Fin t → Fin 3 → Fin n),
      (∀ i j a b, T i a = T j b → i = j ∧ a = b) →
      (∀ i a, H.Adj (T i a) (T i (a + 1))) →
      (∀ i a, H.degree (T i a) = 3) →
      (∀ S : Finset (Fin t), S.Nonempty →
        ∃ i ∈ S, (S.filter (fun j => j ≠ i ∧ ∃ a b, H.Adj (T i a) (T j b))).card ≤ 2) ∧
      (0 < t → ∃ u v, H.Adj u v ∧ (∀ i a, u ≠ T i a) ∧ (∀ i a, v ≠ T i a)) := by
    intro t T hT_inj hT_adj hT_deg
    refine ⟨fun S hSne => ?_, fun ht => ?_⟩
    · obtain ⟨i, hiS, hcard⟩ :=
        E64QuotientPaths.triangle_quotient_deg_le_two H hHno hminimal T hT_inj hT_adj hT_deg S hSne
      exact ⟨i, hiS, by convert hcard using 2⟩
    · by_contra hno_edge
      let I : Finset (Fin n) := Finset.univ.filter (fun v => ∀ i a, v ≠ T i a)
      exact E64QuotientPaths.no_triangle_dominating H hHmin hHno hminimal ht T hT_inj hT_adj hT_deg I
        (fun v => by simp [I])
        (fun x hx y hy hadj => by
          rw [mem_filter] at hx hy
          exact hno_edge ⟨x, y, hadj, hx.2, hy.2⟩)
  by_cases htri : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a
  · by_cases hpent : ∀ a b c d e, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e → ¬ H.Adj e a
    · have hEdgeAll : ∀ u v, H.Adj u v →
          ∃ (k : ℕ) (c : H.Walk u u), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges := by
        intro u v huv
        refine hEdge u v huv ?_
        rw [Finset.disjoint_left]; intro w hwu hwv
        exact htri u v w huv ((H.mem_neighborFinset v w).mp hwv) ((H.mem_neighborFinset u w).mp hwu).symm
      have hVertAll : ∀ v, ∃ (k : ℕ) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 2 := by
        intro v
        exact E64QuotientPaths.non_triangle_vertex_on_pow2_plus_two H hHmin hHno hminimal v
          (fun y₁ y₂ h1 h2 h12 => htri v y₁ y₂ h1 h12 h2.symm)
      exact hHno (hGirth6 n H hHmin htri hpent hHall hDist3 hEdgeAll hVertAll)
    · push Not at hpent
      exact hHno (hShortOdd n H hHmin (Or.inr hpent) hHall hDist3 hEdge hPentPack hTriPack)
  · push Not at htri
    exact hHno (hShortOdd n H hHmin (Or.inl htri) hHall hDist3 hEdge hPentPack hTriPack)

end

end OMA.R_Erdos64_erdos_64_R6

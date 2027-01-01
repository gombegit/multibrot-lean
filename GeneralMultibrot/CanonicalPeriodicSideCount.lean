/-
Private general-degree Multibrot. Uniform finite count of periodic marked
intervals meeting one trimmed ideal segment of diameter ≤ one deck turn.
Constants are deliberately nonoptimized; the count is independent of
absolute iterate period, marking phase and widths.
-/
module
public import GeneralMultibrot.CanonicalTrimmedSideIncidence

@[expose] public section
open Set Filter Topology Complex Metric Function
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

/-- Periodically marked side intervals. Each label is one actual interval
per turn, and no interval spans more than one turn. -/
def SideValid {α : Type*} (l u : α→ℝ) (T : Set ℝ) (p : α×ℤ) : Prop :=
  ∃ x∈T,x∈Ioo (l p.1+p.2) (u p.1+p.2)

theorem side_offset_gap {α : Type*} {l u : α→ℝ} {T : Set ℝ}
    (hlen : ∀ i,u i-l i≤1) (hd : ∀ x∈T,∀ y∈T,|x-y|<1)
    {i : α} {n m : ℤ} (hn : SideValid l u T (i,n)) (hm : SideValid l u T (i,m)) :
    n≤m+1 ∧ m≤n+1 := by
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨y,hy,hy'⟩ := hm
  change x∈Ioo (l i+n) (u i+n) at hx'
  change y∈Ioo (l i+m) (u i+m) at hy'
  have hxy := abs_lt.mp (hd _ hx _ hy)
  constructor
  · by_contra! h
    have e : (m:ℝ)+2≤n := by exact_mod_cast (show m+2≤n by omega)
    linarith [hx'.1,hy'.2,hlen i,hxy.2]
  · by_contra! h
    have e : (n:ℝ)+2≤m := by exact_mod_cast (show n+2≤m by omega)
    linarith [hy'.1,hx'.2,hlen i,hxy.1]

/-- A finite integer code for the actually incident periodic intervals.
At most three codes per marked side (the harmless slack avoids choosing a
minimum). The proof is not a cardinality hypothesis. -/
theorem exists_side_code {α : Type*} {l u : α→ℝ} {T : Set ℝ}
    (hlen : ∀ i,u i-l i≤1) (hd : ∀ x∈T,∀ y∈T,|x-y|<1) :
    ∃ f : α×ℤ→α×Fin 3,InjOn f {p|SideValid l u T p} := by
  classical
  let b : α→ℤ := fun i=>if e : ∃ n : ℤ,SideValid l u T (i,n) then e.choose else 0
  have hb : ∀ i n,SideValid l u T (i,n)→SideValid l u T (i,b i) := by
    intro i n h
    dsimp only [b]
    rw [dif_pos (show ∃ m : ℤ,SideValid l u T (i,m) from ⟨n,h⟩)]
    exact Classical.choose_spec (show ∃ m : ℤ,SideValid l u T (i,m) from ⟨n,h⟩)
  have hbound : ∀ i n,SideValid l u T (i,n)→0≤n-b i+1 ∧ n-b i+1<3 := by
    intro i n h
    have e := side_offset_gap hlen hd h (hb i n h)
    omega
  let f : α×ℤ→α×Fin 3 := fun p=>⟨p.1,if h : SideValid l u T p then
    ⟨(p.2-b p.1+1).toNat,by have e := hbound p.1 p.2 h; omega⟩ else 0⟩
  refine ⟨f,?_⟩
  rintro ⟨i,n⟩ hi ⟨j,m⟩ hj he
  have e : i=j := congrArg Prod.fst he
  subst j
  have hh := congrArg (fun p : α×Fin 3=>p.2.val) he
  simp only [f,dif_pos (show SideValid l u T (i,n) from hi),dif_pos (show SideValid l u T (i,m) from hj)] at hh
  have hn := hbound i n hi
  have hm := hbound i m hj
  congr 1
  omega

/-- Uniform count of genuinely different pairs of marked intervals at the
two ends of a canonical flower. Every actual counted pair must meet both
trimmed ideal endpoint sets. -/
theorem periodic_side_pair_bound {α β : Type*} [Fintype α] [Fintype β]
    {l u : α→ℝ} {l' u' : β→ℝ} {T T' : Set ℝ}
    (hlen : ∀ i,u i-l i≤1) (hlen' : ∀ i,u' i-l' i≤1)
    (hd : ∀ x∈T,∀ y∈T,|x-y|<1) (hd' : ∀ x∈T',∀ y∈T',|x-y|<1)
    {n : ℕ} {f : Fin n→(α×ℤ)×(β×ℤ)} (hi : Injective f)
    (hmark : ∀ j,SideValid l u T (f j).1 ∧ SideValid l' u' T' (f j).2) :
    n≤9*Fintype.card α*Fintype.card β := by
  obtain ⟨g,hg⟩ := exists_side_code hlen hd
  obtain ⟨g',hg'⟩ := exists_side_code hlen' hd'
  let F : Fin n→(α×Fin 3)×(β×Fin 3) := fun i=>(g (f i).1,g' (f i).2)
  have hF : Injective F := by
    intro i j he
    apply hi
    exact Prod.ext (hg (hmark i).1 (hmark j).1 (congrArg Prod.fst he))
      (hg' (hmark i).2 (hmark j).2 (congrArg Prod.snd he))
  have h := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod,mul_assoc,mul_comm,mul_left_comm] using h

end GeneralMultibrot.CanonicalIdeal

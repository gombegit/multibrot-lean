/- Finite simultaneous cofinal extraction. A single narrowed
physical projector is chosen AFTER finitely many true incoming
branches have selected their corrected raw limits; all subsequent
subsequences retain its literal moving-label family. This lemma
combines the individual actual cofinal fixedness theorems without
assuming a simultaneous common chart on infinitely many branches. -/
module
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Filter.AtTopBot.Tendsto
@[expose] public section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitiveFiniteCofinalBranches
set_option autoImplicit false

theorem finite_cofinal_subsequence {I:Type*}[Finite I] {P:I→ℕ→Prop}
    (h:∀i:I,∀σ:ℕ→ℕ,StrictMono σ→
      ∃τ:ℕ→ℕ,StrictMono τ∧∀ᶠ n in atTop,P i (σ (τ n))):
    ∃σ:ℕ→ℕ,StrictMono σ∧∀ᶠ n in atTop,∀i:I,P i (σ n):=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  have aux:∀s:Finset I,∀σ₀:ℕ→ℕ,StrictMono σ₀→
      ∃τ:ℕ→ℕ,StrictMono τ∧∀ᶠ n in atTop,∀i∈s,P i (σ₀ (τ n)):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      intro σ₀ hσ₀
      exact ⟨id,strictMono_id,Eventually.of_forall (fun _ _ he=>False.elim (Finset.notMem_empty _ he))⟩
    | @insert i s hi ih=>
      intro σ₀ hσ₀
      obtain ⟨τ,hτ,hPi⟩:=h i σ₀ hσ₀
      obtain ⟨ρ,hρ,hPs⟩:=ih (σ₀∘τ) (hσ₀.comp hτ)
      refine ⟨τ∘ρ,hτ.comp hρ,?_⟩
      filter_upwards[hρ.tendsto_atTop.eventually hPi,hPs] with n hn hm z hz
      rcases Finset.mem_insert.1 hz with he|he
      · simpa [he,Function.comp_apply] using hn
      · exact hm z he
  obtain ⟨σ,hσ,hP⟩:=aux Finset.univ id strictMono_id
  exact ⟨σ,hσ,hP.mono (fun _ h i=>h i (Finset.mem_univ i))⟩

end GeneralMultibrot.ActualPrimitiveFiniteCofinalBranches

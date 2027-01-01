/- Finite atlas extraction directly from arbitrary ultrafilter
limits of genuine bounded normalized frames. No a priori metrizability
or compact-open topology on the space of polynomial-like germs is
needed. The essential analytic input is the actual common-class
limit and its strict transferred chart membership. -/
module
public import Mathlib.Order.Filter.Ultrafilter.Basic
@[expose] public section
noncomputable section
open Set Filter
namespace GeneralMultibrot.ActualPrimitiveUltrafilterFiniteAtlas

theorem actual_finite_atlas_from_ultrafilter_limits
    {A J:Type*}(P:J→Set A)
    (hCover:∀l:Ultrafilter A,∃j:J,∀ᶠ a in l,a∈P j):
    ∃s:Finset J,∀a:A,∃j∈s,a∈P j:=by
  classical
  by_contra hn
  push Not at hn
  let C:Set (Set A):=range fun j:J=>(P j)ᶜ
  have hFinite:∀T:Finset (Set A),(↑T:Set (Set A))⊆C→(⋂₀(↑T:Set (Set A))).Nonempty:=by
    intro T hT
    have hChoose:∀t:T,∃j:J,(P j)ᶜ=(t:Set A):=fun t=>hT t.2
    choose j hj using hChoose
    let s:Finset J:=Finset.univ.image j
    obtain ⟨a,ha⟩:=hn s
    refine ⟨a,mem_sInter.2 ?_⟩
    intro t ht
    let t':T:=⟨t,ht⟩
    have hjs:j t'∈s:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hnot:a∉P (j t'):=ha _ hjs
    have hmem:a∈(P (j t'))ᶜ:=hnot
    rw [hj t'] at hmem
    exact hmem
  obtain ⟨l,hl⟩:=Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty C hFinite
  obtain ⟨j,hj⟩:=hCover l
  have hNot:∀ᶠ a in l,a∉P j:=hl (mem_range_self j)
  obtain ⟨a, ha, hb⟩ := (hj.and hNot).exists
  exact hb ha

/-- The same finite atlas must work for two different local uses:
actual selected bounded-frame points and all recovered limiting
frames of the same class. Tagging the disjoint union prevents
silently choosing a separate atlas in the recovery argument. -/
theorem actual_joint_finite_atlas_from_ultrafilter_limits
    {A B J:Type*}(P:J→Set A)(Q:J→Set B)
    (hCover:∀l:Ultrafilter (A⊕B),∃j:J,∀ᶠ x in l,
      Sum.elim (fun a=>a∈P j) (fun b=>b∈Q j) x):
    ∃s:Finset J,(∀a:A,∃j∈s,a∈P j)∧(∀b:B,∃j∈s,b∈Q j):=by
  obtain ⟨s,hs⟩:=actual_finite_atlas_from_ultrafilter_limits
    (fun j=>{x|Sum.elim (fun a=>a∈P j) (fun b=>b∈Q j) x}) hCover
  exact ⟨s,fun a=>hs (Sum.inl a),fun b=>hs (Sum.inr b)⟩
end GeneralMultibrot.ActualPrimitiveUltrafilterFiniteAtlas

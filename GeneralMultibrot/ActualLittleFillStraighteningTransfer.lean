/-
Exact dynamical transfer between an actual polynomial-like little filled
set and the trapped set of its global extension; thereafter a global
homeomorphic conjugacy carries boundedness to the true Multibrot Julia fill.
-/
module
public import GeneralMultibrot.ActualReturnAnalyticCollars
public import GeneralMultibrot.ActualPrincipalStraightening
public import GeneralMultibrot.ActualExtensionEscape

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RigidityGlobalTransfer
noncomputable section
namespace GeneralMultibrot.ActualLittleFillStraighteningTransfer
set_option maxHeartbeats 1000000

/-- Exact equality of trapped sets from the same physical return,
injective coordinate on its full target, and equality of the restricted
extension with the actual return in that coordinate. -/
theorem trapped_image_eq {d n:ℕ} {c:ℂ} (L:LittleReturn d c n) {ψ Q:ℂ→ℂ}
    (hψ:InjOn ψ L.V)
    (hconj:∀z∈L.U,Q (ψ z)=ψ ((criticalIter d c)^[n] z)) :
    ψ '' littleFill L = {w:ℂ|∀n:ℕ,Q^[n] w∈ψ '' L.U} := by
  let F := (criticalIter d c)^[n]
  have hUV : L.U⊆L.V := subset_closure.trans L.closureIn
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have he : ∀j:ℕ,Q^[j] (ψ z)=ψ (F^[j] z) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hconj _ (hz j)]
    intro j
    rw [he j]
    exact mem_image_of_mem ψ (hz j)
  · intro hw
    obtain ⟨z,hz,hez⟩ := show w∈ψ '' L.U by simpa using hw 0
    have hprop : ∀j:ℕ,F^[j] z∈L.U ∧ Q^[j] w=ψ (F^[j] z) := by
      intro j
      induction j with
      | zero => exact ⟨hz,hez.symm⟩
      | succ j ih =>
        have he : Q^[j+1] w=ψ (F^[j+1] z) := by
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.2,hconj _ ih.1]
        obtain ⟨p,hp,hep⟩ := hw (j+1)
        have hFv : F^[j+1] z∈L.V := by rw [Function.iterate_succ_apply']; exact L.maps ih.1
        have hx := hψ (hUV hp) hFv (hep.trans he)
        exact ⟨hx ▸ hp,he⟩
    exact ⟨z,fun j=>(hprop j).1,hez⟩

/-- Actual global homeomorphic conjugacy transfers bounded orbits for
any source map, not just a monic polynomial. -/
theorem bounded_conjugate_iff {Q F:ℂ→ℂ} {S:ℂ≃ₜℂ}
    (hconj:∀z:ℂ,S (Q z)=F (S z)) (z:ℂ) :
    IsBounded (range fun n:ℕ=>Q^[n] z) ↔ IsBounded (range fun n:ℕ=>F^[n] (S z)) := by
  have he : ∀n:ℕ,S (Q^[n] z)=F^[n] (S z) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hconj,ih]
  have him : S '' (range fun n:ℕ=>Q^[n] z)=range fun n:ℕ=>F^[n] (S z) := by
    ext w
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(he n).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨Q^[n] z,⟨n,rfl⟩,he n⟩
  constructor
  · intro hz
    exact him ▸ bounded_image_homeomorph S hz
  · intro hz
    have hb := bounded_image_homeomorph S.symm hz
    rw [←him,←Set.image_comp] at hb
    have he : (⇑S.symm:ℂ→ℂ) ∘ (⇑S:ℂ→ℂ) = id := funext S.symm_apply_apply
    rw [he,Set.image_id] at hb
    exact hb

/-- Compact restriction of a coordinate-plus-homeomorphic conjugacy. -/
theorem little_fill_homeomorphism_of_image {d n:ℕ} {c a:ℂ}
    (L:LittleReturn d c n) {f:ℂ→ℂ} (hf:ContinuousOn f (littleFill L))
    (hi:InjOn f (littleFill L)) (himg:f '' littleFill L=filledJuliaSet d a) :
    ∃ χ:littleFill L ≃ₜ filledJuliaSet d a,∀ z:littleFill L,(χ z:ℂ)=f z := by
  let g : littleFill L→filledJuliaSet d a := fun z=>
    ⟨f z,by rw [←himg]; exact mem_image_of_mem f z.2⟩
  have hgcont : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hginj : Injective g := fun x y h=>Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h))
  have hgsur : Surjective g := by
    intro w
    have hw : w.val∈f '' littleFill L := himg.symm ▸ w.2
    obtain ⟨z,hz,he⟩ := hw
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  haveI : CompactSpace (littleFill L) := isCompact_iff_compactSpace.mp (littleFill_isCompact L)
  let χ := (Equiv.ofBijective g ⟨hginj,hgsur⟩).toHomeomorphOfContinuousClosed hgcont hgcont.isClosedMap
  exact ⟨χ,fun z=>rfl⟩

end GeneralMultibrot.ActualLittleFillStraighteningTransfer

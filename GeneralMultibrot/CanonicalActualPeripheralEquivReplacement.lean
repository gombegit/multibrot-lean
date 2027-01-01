/-
Private general-degree Multibrot. Genuine same-flower essential
inverse replacement: normalize the initial deck turn and retain
the EXACT relative terminal turn. The actual peripheral inverse
real map transports BOTH prescribed intervals; its true physical
cover equation guarantees avoidance of every lift of the actual
chosen forbidden target arc. This treats lower-lower essential
classes without forcing them into a nontrivial Arc type.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedInverseReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal

/-- A chosen representative of the very same normalized marked
peripheral class has its true two endpoints in the original
translated target intervals after ONE common deck shift. The
relative turn is preserved exactly, not just modulo one. -/
theorem actual_peripheral_equiv_inverse_replacement
    {Y Y':Set ℂ} {P Q:ℂ→ℂ} {h k:ℝ}
    {N':Filter ℂ} (A':AF Y' N' Q k)
    {F T R:ℂ→ℂ}
    (Rd:DifferentiableOn ℂ R (S k)) (Rm:MapsTo R (S k) (S h))
    (TR:∀ z∈S k,T (R z)=z)
    (hPhysical:∀ z∈S h,Q (T z)=F (P z))
    {κ:ℝ→ℝ} (hκ:StrictMono κ)
    (Rlo:∀x:ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (κ x:ℂ)))
    {J L:Set ℝ} (α:ProperIdealPath k 0 0 J L)
    {a b c d:ℝ} (n:ℤ)
    (ha:(α.path 0).re+(n:ℝ)∈Ioo a b)
    (hb:(α.path 1).re+(n:ℝ)∈Ioo c d)
    {Bad:Set ℂ} (hAvoid:∀ t∈Ioo (0:I) 1,Q (α.path t)∉Bad) :
    ∃ β:ProperIdealPath h 0 0 (Ioo (κ a) (κ b)) (Ioo (κ c) (κ d)),
      (β.path 0).re=κ ((α.path 0).re+(n:ℝ))∧
      (β.path 1).re=κ ((α.path 1).re+(n:ℝ))∧
      (∀ t∈Ioo (0:I) 1,F (P (β.path t))=Q (α.path t))∧
      ∀ t∈Ioo (0:I) 1,P (β.path t)∉F⁻¹'Bad := by
  obtain ⟨β,hβ0,hβ1,hβ⟩:=actual_same_flower_inverse_marked_replacement Rd Rm hκ Rlo α n ha hb
  have hPhys(t:I)(ht:t∈Ioo (0:I) 1):F (P (β.path t))=Q (α.path t) := by
    rw [←hPhysical _ (β.interior t ht),hβ t ht,TR _ (add_mem (α.interior t ht) n),A'.per (α.interior t ht) n]
  exact ⟨β,hβ0,hβ1,hPhys,fun t ht he=>hAvoid t ht (hPhys t ht ▸ he)⟩

end GeneralMultibrot.CanonicalFullContinuum

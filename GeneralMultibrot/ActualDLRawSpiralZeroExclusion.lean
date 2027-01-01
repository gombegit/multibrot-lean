/- Actual H4 zero-contact obstruction for the SPIRAL branch.
The old and new raw accesses at time zero share the very same
old real lower mark x. A singleton ContactWitness suffices;
the true free-side order theorem then places a nonempty real
interval between x and x, contradiction. No positive prefix
or prior physical crossing is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualDLSpiralLowGerm
public import GeneralMultibrot.ActualDLCompleteContactExcursion
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine lower ideal point is a valid exact contact witness.
The later physical path is allowed to begin directly at this
point, not only at an interior added component. -/
theorem actual_H4_zero_contact_witness (h k:ℝ)(J:ℂ→ℂ)(x:ℝ):
    ContactWitness h k J x (x:ℂ):=by
  exact ⟨{(x:ℂ)},isCompact_singleton,isPreconnected_singleton,mem_singleton _,mem_singleton _,
    fun _ hz=>Or.inl (mem_singleton_iff.1 hz)⟩

/-- At zero split the literal same old/new lower lifts are
already a contact g(0)=x. The actual spiral inequalities and
the physical free interval (with calibrated real return
degree D≥2) contradict that ideal contact. -/
theorem actual_H4_raw_spiral_zero_impossible
    {U K T:Set ℂ}(A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (hTop:∀r∈Ioo (0:ℝ) A.h,∃δ>0,∀z∈S B.h,B.h-δ<z.im → r<(J z).im)
    {D:ℕ}(hD:2≤D)(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D:ℝ))
    {a c a₀ x:ℝ}(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    {b:ℝ→ℝ}(hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T \ K)))
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S B.h∧g₀ t=J (γ₀ t))
    (hRef:ContactWitness A.h B.h J a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ipar,γ t∈S B.h∧g t=J (γ t))(hZero:g 0=(x:ℂ))
    {η:ℝ}(hη:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<x-a₀∧μ η-μ η₀≤x-a₀+1)∨
      (x-a₀< -17∧x-a₀-1≤μ η-μ η₀)):
    False:=by
  have hBand':=actual_spiral_free_side_anchor_band_low A B RA Jd Jm Ji Jp hTop μ hμm hμp ha hc
    hb hBack hFree gc₀ hg₀ hRef hη₀
  have hBand:∀w∈Ioo a c,μ (b w)∈Icc (μ η₀-(D:ℝ)) (μ η₀+(D:ℝ)):=by
    intro w hw
    exact ⟨(sub_le_self _ (by positivity)).trans (hBand' w hw).1.le,(hBand' w hw).2.le⟩
  have hContact:ContactWitness A.h B.h J x (g 0):=hZero.symm ▸ actual_H4_zero_contact_witness A.h B.h J x
  obtain ⟨n,hOrder⟩:=actual_spiral_corridor_integer_order_low A B RA Jd Jm Ji Jp hTop hD μ hμm hμp
    hac ha hc hb hBack hFree hBand gc hg hContact hη hSpiral
  rcases hOrder with h|h <;> linarith [h.1,h.2,hac]

end GeneralMultibrot.ActualDLRealAttachment

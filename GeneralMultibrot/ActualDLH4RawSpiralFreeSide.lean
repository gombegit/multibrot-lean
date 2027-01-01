/- Raw short H4 zero-exclusion by the genuine fixed physical free side. The inflated source bush
can have additional inverse components elsewhere in the previous outer
sewn cap. Only its genuine local monotone real degree is used; the full
pruned fat return remains an actual proper covering. -/
module
public import GeneralMultibrot.ActualDLSpiralLowGerm
public import GeneralMultibrot.ActualDLLaggedSpiralRegistry
public import GeneralMultibrot.ActualDLSpiralFromPhysicalPetal
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLFixedSewnTargetWaves GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPhysicalSpiralRegistry GeneralMultibrot.ActualDLSourcePrefixReservoir
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLSewnPeriodicTargetWaves GeneralMultibrot.ActualDLPhysicalSpiralFixedSide
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 3000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_raw_spiral_off_zero {d t e:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L T E E' Q Q':Set ℂ}(A₀:FilledEnd Y K)(B₀:FilledEnd Y' L)
    (Ret:MarkedReturn A₀ B₀ ((criticalIter d c)^[t]) e)(he:0<e)
    {Dmax m:ℕ}(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (hKG:K⊆filledJuliaSet d c)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (hE:IsCompact E)(hEn:E.Nonempty)(hEA:Attached hd c E)
    (hE':IsCompact E')(hEE':E⊆E')
    (hE'W:E'⊆K∩((criticalIter d c)^[t])⁻¹'T)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQ':IsCompact Q')(hQ'c:IsConnected Q')(hQ'f:IsPreconnected Q'ᶜ)(hQ'n:Q'.Nontrivial)
    (hQE:Q⊆E)(hQ'T:Q'⊆T)
    {z:ℂ}(hz:(criticalIter d c)^[t] z∈Q')(hComp:Q=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q') z)
    {w:ℂ}(hw:w∈Q')(hwReg:w∉criticalValueSet d c t)
    (A:RingCoordinates A₀.D (A₀.H ''E))(A':RingCoordinates A₀.D (A₀.H ''E'))
    (D₀:RingCoordinates B₀.D (B₀.H ''Q'))(D:RingCoordinates B₀.D (B₀.H ''T))
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {M:ℝ}(hM:0≤M)(V:FixedTargetWaves d D₀ D RD₀ M Dmax m)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'(A₀.H ''E'))ᶜ)
    {D':ℕ}(hD':2≤D')(μ:ℝ→ℝ)(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(D':ℝ))
    {a₀:ℝ}{w₀:ℂ}(hOcc:MixedContactLabel (T:=A₀.H ''E') A RA a₀ w₀)(hw₀:w₀∈S A.h)
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S A'.h∧g₀ t=J₀ (γ₀ t))
    (hC₀:ContactWitness A.h A'.h J₀ a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {g γ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ipar,γ t∈S A'.h∧g t=J₀ (γ t))
    {xRaw η:ℝ}(hZero:g 0=(xRaw:ℂ))(hη:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    (hSpiral:(17<xRaw-a₀∧μ η-μ η₀≤xRaw-a₀+1)∨
      (xRaw-a₀< -17∧xRaw-a₀-1≤μ η-μ η₀)):False:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let W:=K∩F⁻¹'T
  have hEW:E⊆W:=hEE'.trans hE'W
  have hWK:W⊆K:=inter_subset_left
  have hWT:W⊆F⁻¹'T:=inter_subset_right
  obtain ⟨hWc,hWp,hWf,hWn,hWF,hWcomp,B,⟨RB⟩,⟨R⟩⟩:=
    actual_pruned_source_ring_fixed_target hd A₀ B₀ Ret he hL hLc hLf hLn hT hTc hTf hTn hTL hx hK hCV hRet D
  have hEcap:A₀.H ''E⊆A₀.D:=(image_mono (hEW.trans (hWK.trans A₀.KV))).trans A₀.HV
  have hE'cap:A₀.H ''E'⊆A₀.D:=(image_mono (hE'W.trans (hWK.trans A₀.KV))).trans A₀.HV
  have hWcap:A₀.H ''W⊆A₀.D:=(image_mono (hWK.trans A₀.KV)).trans A₀.HV
  have hEgeom:=hE.image A₀.H.continuous
  have hE'geom:=hE'.image A₀.H.continuous
  have hWgeom:=hWc.image A₀.H.continuous
  have hReg:=actual_sewn_attachment_regions hc A₀ hWc hWp.isPreconnected (hWK.trans hKG) hWK hE hEW hEA
  obtain ⟨J,Jd,Jm,Ji,Je,Jp,JIm⟩:=actual_nested_ring_inclusion_lift (image_mono hEW) (hEn.image A₀.H) A B
  have hOccupied:RA.axisPhase a₀∈closure (A.theta '' ((A₀.H ''W)\(A₀.H ''E))) :=
    closure_mono (image_mono (sdiff_subset_sdiff_left (image_mono hE'W))) (actual_added_contact_mark_occupied A RA hOcc hw₀)
  obtain ⟨i,a,b,β,j,ha,hac,hb,hβ,hBack,hFree,hCal⟩:=
    actual_spiral_fixed_side_from_actual_inverse_petal (hd:=hd) A₀ B₀ Ret hQ hQc hQf hQn hQ' hQ'c hQ'f hQ'n
      hE hQE hEW hWK hQ'T hTL hWc hT hz hComp hw hwReg hWT A B D₀ D RA RD₀ Jd Jm Ji Je Jp JIm R V hOccupied
  have hTop₀:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S A'.h,A'.h - δ < z.im → r < (J₀ z).im:=
    fun r hr=>actual_nested_ring_upper_escape A₀.Dopen hEgeom hE'geom hEcap hE'cap A A' J₀m J₀e hr.1 hr.2
  have hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im:=
    fun r hr=>actual_nested_ring_upper_escape A₀.Dopen hEgeom hWgeom hEcap hWcap A B Jm Je hr.1 hr.2

  have hFree₀:∀x∈Ioo a b,RA.axisPhase x∉closure (A.theta '' ((A₀.H ''E')\(A₀.H ''E))):=
    fun x hx he=>hFree x hx (closure_mono (image_mono (sdiff_subset_sdiff_left (image_mono hE'W))) he)
  obtain ⟨b₀,_,hM₀,hB₀⟩:=actual_nested_free_side_transition A₀.Dopen hE'geom hE'cap
    (image_mono hEE') A A' RA J₀d J₀i J₀e J₀Im hac hFree₀
  have hBack₀:∀x∈Ioo a b,Tendsto J₀ (𝓝[S A'.h] (b₀ x:ℂ)) (𝓝 (x:ℂ)):=fun x hx=>(hB₀ x hx).2
  have hBand':=actual_spiral_free_side_anchor_band_low A A' RA J₀d J₀m J₀i J₀p hTop₀ μ hμm hμp ha hb
    hM₀ hBack₀ hFree₀ gc₀ hg₀ hC₀ hη₀
  have hBand:∀x∈Ioo a b,μ (b₀ x)∈Icc (μ η₀-(D':ℝ)) (μ η₀+(D':ℝ)):=by
    intro x hx
    exact ⟨(sub_le_self _ (by positivity)).trans (hBand' x hx).1.le,(hBand' x hx).2.le⟩
  have hContact:ContactWitness A.h A'.h J₀ xRaw (g 0):=by
    rw [hZero]
    exact ⟨{(xRaw:ℂ)},isCompact_singleton,isPreconnected_singleton,mem_singleton _,mem_singleton _,
      fun _ hz=>Or.inl (mem_singleton_iff.1 hz)⟩
  obtain ⟨n,hOrder⟩:=actual_spiral_corridor_integer_order_low A A' RA J₀d J₀m J₀i J₀p hTop₀ hD' μ hμm hμp
    hac ha hb hM₀ hBack₀ hFree₀ hBand gc hg hContact hη hSpiral
  rcases hOrder with h|h <;> linarith [h.1,h.2,hac]

end GeneralMultibrot.ActualDLRealAttachment

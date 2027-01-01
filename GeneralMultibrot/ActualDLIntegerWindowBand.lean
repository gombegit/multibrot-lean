/- A genuine ordered pair of ordinary circular boundary marks and a
complete ordered integer fiber. Every real point with bounded return
label lies in the *same* open window component as the anchored
zero mark. Both signs and one full turn are kept exactly. -/
module
public import GeneralMultibrot.ActualDLOrderedIntegerMarks
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels GeneralMultibrot.ActualDLOrderedIntegerMarks
namespace GeneralMultibrot.ActualDLIntegerWindowBand
set_option maxHeartbeats 1400000

/-- Positive global angle labels of the two window endpoints are
taken in the same turn after marker zero. If the integer M and
D−M marks lie on the window near the anchor, then all real labels
between −M and M do too. This includes the entire subintervals,
not merely their integer samples. -/
theorem actual_integer_band_in_window {D M:ℕ}(hM:0<M)(hMD:2*M<D)
    {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    (B:Fin D→ℝ)(hB:StrictMono B)(hB1:∀i,B i<B ⟨0,by omega⟩+1)
    {l r:ℝ}(hRight:B ⟨M,by omega⟩<r)(hLR:r<l)(hLeft:l<B ⟨D-M,by omega⟩)
    {C O:Set ℂ}(hCO:Disjoint C O)
    (hCover:C∪O=sphere (0:ℂ) 1\{phaseAngle l,phaseAngle r})
    (hComp:∀J:Set ℂ,J⊆sphere (0:ℂ) 1\{phaseAngle l,phaseAngle r}→IsPreconnected J→J⊆C∨J⊆O)
    (hC0:phaseAngle (B ⟨0,by omega⟩)∈C)
    {a:ℝ}(ha:R.axisPhase a=phaseAngle (B ⟨0,by omega⟩))
    {b:ℝ→ℝ}(hb:StrictMono b)(hbP:∀x,b (x+1)=b x+(D:ℝ))
    (hMarks:∀i x,R.axisPhase x=phaseAngle (B i)→∃j:ℤ,b a-b x=j):
    ∀x:ℝ,|b x-b a|≤M→R.axisPhase x∈C:=by
  let i₀:Fin D:=⟨0,by omega⟩
  let i₁:Fin D:=⟨M,by omega⟩
  let i₂:Fin D:=⟨D-M,by omega⟩
  change B i₁<r at hRight
  change l<B i₂ at hLeft
  have h0r:B i₀<r:=(hB (show i₀ < i₁ by exact hM)).trans hRight
  have hl0:l<B i₀+1:=hLeft.trans (hB1 i₂)
  have hA0:B i₀∈Ioo (l-1) r:=⟨by linarith,h0r⟩
  let J:=phaseAngle '' Ioo (l-1) r
  have hJ:IsPreconnected J:=isPreconnected_Ioo.image _ (show Continuous phaseAngle by unfold phaseAngle;fun_prop).continuousOn
  have hJsub:J⊆sphere (0:ℂ) 1\{phaseAngle l,phaseAngle r}:=by
    rintro z ⟨s,hs,rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_phaseAngle _),?_⟩
    rintro (he|he)
    · obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
      have hh:(j:ℝ)<0:=by linarith[hs.2]
      have hh':(-1:ℝ)<j:=by linarith[hs.1]
      have h1:j<0:=by exact_mod_cast hh
      have h2:(-1:ℤ)<j:=by exact_mod_cast hh'
      omega
    · obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
      have hh:(j:ℝ)<0:=by linarith[hs.2]
      have hh':(-1:ℝ)<j:=by linarith[hs.1,hLR]
      have h1:j<0:=by exact_mod_cast hh
      have h2:(-1:ℤ)<j:=by exact_mod_cast hh'
      omega
  have hJC:J⊆C:=(hComp J hJsub hJ).resolve_right (fun h=>disjoint_left.1 hCO hC0 (h ⟨B i₀,hA0,rfl⟩))
  obtain ⟨S,u,_,hSm,_,hSa,hSP,hPhase,_,huI,huS,_,huB⟩:=
    actual_ordered_integer_mark_calibration (D:=D) (by omega) R B hB hB1 ha hb hbP hMarks
  intro x hx
  have hxB:=abs_le.1 hx
  have hLow:u i₁≤x:=hb.le_iff_le.1 (by rw[huB];change b a-(M:ℝ)≤b x;linarith[hxB.1])
  have hBi:b (u i₂+1)=b a+(M:ℝ):=by
    rw[hbP,huB];change b a-((D-M:ℕ):ℝ)+D=b a+M
    rw[Nat.cast_sub (by omega:M≤D)];ring
  have hHigh:x≤u i₂+1:=hb.le_iff_le.1 (by rw[hBi];linarith[hxB.2])
  have hP:B i₀-S x∈Ioo (l-1) r:=by
    have h1:=hSm.monotone hLow
    rw[huS] at h1
    have h2:=hSm.monotone hHigh
    rw[hSP,huS] at h2
    constructor <;> linarith[hRight,hLeft,h1,h2]
  rw[hPhase]
  exact hJC ⟨_,hP,rfl⟩

end GeneralMultibrot.ActualDLIntegerWindowBand

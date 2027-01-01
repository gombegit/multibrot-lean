/-
Actual wave inequality from literal physical immersion, proper
annular return, and two correctly calibrated free slots of the
same marked tree side. No abstract leaf decomposition survives.
The tree/slot data are geometric inputs constructed separately.
-/
module
public import GeneralMultibrot.ActualDLWaveLeafCases
public import GeneralMultibrot.ActualDLReturnArcLift
public import GeneralMultibrot.ActualDLHorizontalLiftPinning
public import GeneralMultibrot.ActualDLPhysicalEscapeTail
public import GeneralMultibrot.ActualAnnularHeightDegree

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory Metric unitInterval Bornology
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S bx_pt)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalJointOpenLift (linePt linePt_re linePt_im)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualDLOrderedStrip GeneralMultibrot.ActualDLWaveLiftAdapter
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly GeneralMultibrot.ActualDLWaveAELowerWidth
open GeneralMultibrot.ActualDLCoreLiftWidth
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2700000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The geometric data of one genuine free ordinary slot. Its
lower-axis mark comparison is along the SAME physical inclusion and
return, rather than assuming a power map in an arbitrary chart. -/
structure CalibratedFreeSlot {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (J:ℂ→ℂ){ι:ℂ→ℂ}(E:EndTransport A.P C.P ι A.h C.h)
    (ν:ℝ→ℝ)(u v:ℝ)(j:ℤ) where
  a:ℝ
  c:ℝ
  ac:a<c
  b:ℝ→ℝ
  mono:StrictMonoOn b (Ioo a c)
  back:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ))
  free:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K))
  left:u≤E.k a
  right:E.k c≤v
  cal:∀z∈Ioo u v,∃w∈Ioo a c,ν (b w)=z+(j:ℝ)

/-- Actual complete wave prefix crosses each of the two fixed
physical free slots, after exact common-cap end transport. -/
theorem actual_horizontal_wave_two_slots {U K T V Q:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTc:IsCompact T)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P C.P ι A.h C.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {F R:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)
    (Fd:DifferentiableOn ℂ F (S B.h))(Rd:DifferentiableOn ℂ R (S C.h))
    (Fm:MapsTo F (S B.h) (S C.h))(Rm:MapsTo R (S C.h) (S B.h))
    (FR:∀z∈S C.h,F (R z)=z)(RF:∀z∈S B.h,R (F z)=z)
    (Fp:∀z∈S B.h,F (z+1)=F z+(D:ℂ))
    {ν:ℝ→ℝ}(νm:StrictMono ν)(νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {u v:ℝ}(huv:u<v){j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E ν u v j)(S₂:CalibratedFreeSlot A B C RA J E ν u v k)
    {p r:ℂ}(Γ:Path p r)(hp:p∈K)(hr:r∈K)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(Γi:InjOn Γ.extend Ipar)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {η:ℝ→ℂ}(ηc:ContinuousOn η Ipar)(ηm:MapsTo η Ipar (S C.h))
    (ηP:∀t∈Ipar,C.P (η t)=ι (Γ.extend t))
    {x y:ℝ}(hx:x≤u)(hy:v≤y)
    (η0:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))(η1:Tendsto η (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))):
    ∃δ₁ δ₂:Curve Ipar ℂ,
      Subcurve (smoothCurve Γ.extend Γd.continuousOn) δ₁∧
      Subcurve (smoothCurve Γ.extend Γd.continuousOn) δ₂∧
      Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp Rd Rm) j) u v m δ₁)∧
      Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp Rd Rm) k) u v m δ₂):=by
  obtain ⟨g,gc,gd,gm,he,x',y',hg0,hg1,hx',hy'⟩:=
    actual_horizontal_complete_lift hU hK A C RA E Γ hp hr Γd hΓ ηc ηm ηP η0 η1
  have hSimple:InjOn (A.P∘g) Ipar:=fun t ht t' ht' heq=>Γi ht ht'
    ((he t ht).1.symm.trans (heq.trans (he t' ht').1))
  have hOne {l:ℤ}(Z:CalibratedFreeSlot A B C RA J E ν u v l):
      ∃δ:Curve Ipar ℂ,Subcurve (smoothCurve Γ.extend Γd.continuousOn) δ∧
        Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp Rd Rm) l) u v m δ):=by
    have hL:x'≤Z.a:=E.km.le_iff_le.mp (hx'.trans_le (hx.trans Z.left))
    have hR:Z.c≤y':=E.km.le_iff_le.mp (Z.right.trans (hy.trans_eq hy'.symm))
    obtain ⟨W⟩:=actual_DL5_physical_crossing hU hK hTc hKT A B RA RB Jd Jm Ji Je JImage hTop
      Z.ac Z.mono Z.back Z.free hRegions gc.continuousOn gd gm Γ.continuous_extend
      (fun t ht=>(he t ht).1.symm) (by simpa using hp) (by simpa using hr) hL hR hg0 hg1
    obtain ⟨δ,hSub,hArc⟩:=actual_return_arc_lift_from_crossing gd gm hSimple W hD hDm Fd Rd
      Fm Rm FR RF Fp νm νL huv Z.cal
    have hEq:smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)=
      smoothCurve Γ.extend Γd.continuousOn:=smoothCurve_eqOn (fun t ht=>(he t ht).1)
    exact ⟨δ,hEq ▸ hSub,hArc⟩
  obtain ⟨δ₁,hS₁,hA₁⟩:=hOne S₁
  obtain ⟨δ₂,hS₂,hA₂⟩:=hOne S₂
  exact ⟨δ₁,δ₂,hS₁,hS₂,hA₁,hA₂⟩

/-- Theorem B analytic inequality from actual ring geometry and
literal two marked free slots. The wave is lifted from its actual
embedded core; discard only the true null transverse endpoint set.
Its vertical/escaping and horizontal components are *derived*. -/
theorem actual_physical_wave_width {U K T V Q O:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hK:IsCompact K)(hTc:IsCompact T)
    (hKT:K⊆T)(hTU:T⊆U)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P C.P ι A.h C.h)
    (hi:DifferentiableOn ℂ ι U)(hn:∀z∈U,deriv ι z≠0)
    (hO:IsOpen O)(hOU:O⊆U)(hIO:InjOn ι O)(hKO:K⊆O)(hIQ:ι '' K=Q)(hInv:U∩ι⁻¹'Q⊆K)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {F R:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)
    (Fd:DifferentiableOn ℂ F (S B.h))(Rd:DifferentiableOn ℂ R (S C.h))
    (Fm:MapsTo F (S B.h) (S C.h))(Rm:MapsTo R (S C.h) (S B.h))
    (FR:∀z∈S C.h,F (R z)=z)(RF:∀z∈S B.h,R (F z)=z)
    (Fp:∀z∈S B.h,F (z+1)=F z+(D:ℂ))
    {ν:ℝ→ℝ}(νm:StrictMono ν)(νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {u v W:ℝ}{j k:ℤ}(hjk:∀n:ℤ,j-k≠n*(D:ℤ))
    (S₁:CalibratedFreeSlot A B C RA J E ν u v j)(S₂:CalibratedFreeSlot A B C RA J E ν u v k)
    {qMap qInv:ℂ→ℂ}{X Y:ℝ→ℝ}(H:FullWaveRect C.h u v W qMap qInv X Y):
    W≤2*(D:ℝ)*C.h⁻¹+24*(m:ℝ)+52:=by
  have hW:0≤C.h⁻¹:=inv_nonneg.mpr C.chart.af.h_pos.le
  by_cases h5:5<W
  · have h4:4<W:=by linarith
    let q:=baseCoreChart C.P qInv
    obtain ⟨L,_,hLS,hLow,hEnds⟩:=actual_wave_inverse_collar_seed C H h4 hU hi hn hO hOU hIO hKO hIQ
    have hqi:InjOn q (Bx (W-4)):=actual_core_chart_inj H.base C.fibers
    have hAvoid:∀z∈Bx (W-4),q z∉Q:=by
      intro z hz
      have hz':z+4∈Bx W:=by
        change (z+4).re∈Ioo 0 W∧(z+4).im∈Ipar
        simp only [add_re,add_im,show (4:ℂ).re=(4:ℝ) by norm_num,show (4:ℂ).im=0 by norm_num,add_zero]
        exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
      exact (C.chart.af.maps (H.base.rect.qm hz')).2
    have hCases:=actual_ae_maximal_wave_leaf_cases L (hUc.isBounded.subset subset_closure)
      hqi hK hKO hO hOU hIO hIQ hInv hLS hLow hEnds hAvoid
    let Γ:Set (Curve Ipar ℂ):={γ|∃x:ℝ,∃hx:x∈Ioo 0 (W-4),∃A₀:ActualWaveLeafCase (S₀:=K) L x hx,
      γ=smoothCurve A₀.g A₀.gd.continuousOn}
    let Exit:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ T)∧
      ∀C₀:Set ℂ,IsCompact C₀→C₀⊆U→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C₀}
    have hLower:ENNReal.ofReal (W-4)≤width volume Γ:=by
      apply actual_wave_lower_width_overflow_ae H.base h4 C.chart.af.diff C.fibers hU hi hn Γ
      filter_upwards [hCases] with x hx hx'
      obtain ⟨A₀⟩:=hx hx'
      have hLine:linePt x=ActualDLVerticalMeasure.line x:=by funext t;rfl
      exact ⟨A₀.g,A₀.gd,A₀.gm,⟨x,hx',A₀,rfl⟩,by simpa only [targetLeaf,hLine] using A₀.sub⟩
    have he:=GeneralMultibrot.ActualAnnularHeightDegree.actual_strip_equiv_exact_degree_height
      B.chart.af.h_pos C.chart.af.h_pos (show 0<(D:ℤ) by exact_mod_cast hD)
      Fd Rd Fm Rm RF FR (by simpa using Fp)
    have he':(D:ℝ)*B.h=C.h:=by exact_mod_cast he
    have hi':B.h⁻¹=(D:ℝ)*C.h⁻¹:=by
      rw [←he']
      field_simp
    have hExit:width volume Exit≤ENNReal.ofReal ((D:ℝ)*C.h⁻¹):=by
      have hb:=actual_escaping_family_ring_width hU hUc hTc hTU B Exit (fun _ h=>h)
      rw [←hi',ENNReal.ofReal_inv_of_pos B.chart.af.h_pos]
      exact hb
    obtain ⟨Pd,Pn,_,hFib⟩:=actual_return_projection_deck B hD Fd Rd Fm Rm FR RF Fp
    apply actual_wave_width_from_marked_arcs H.base h5 D hjk Pd Pn hFib m Γ Exit hW hExit hLower
    intro γ hγ
    obtain ⟨x,hx,A₀,rfl⟩:=hγ
    rcases A₀.modes with hEsc|⟨p,r,α,hp,hr,hα,hPath⟩
    · exact Or.inl ⟨A₀.g,A₀.gd,A₀.gm,rfl,A₀.start.mono_right (nhdsSet_mono hKT),hEsc⟩
    right
    let η:ℝ→ℂ:=qInv∘ActualDLVerticalMeasure.line (x+4)
    have hs:x+4∈Ioo 0 W:=⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hηm:MapsTo η Ipar (S C.h):=fun t ht=>H.base.rect.qm (CanonicalQuadCore.bx_pt hs ht)
    have hηc:ContinuousOn η Ipar:=H.base.rect.qd.continuousOn.comp
      (ActualDLVerticalMeasure.line_d _).continuous.continuousOn (fun t ht=>CanonicalQuadCore.bx_pt hs ht)
    have hηEq:∀t∈Ipar,C.P (η t)=ι (α.extend t):=by
      intro t ht
      rw [(hα t ht).1,(hα t ht).2]
      change C.P (qInv (ActualDLVerticalMeasure.line (x+4) t))=C.P (qInv (linePt x t+4))
      have he:ActualDLVerticalMeasure.line (x+4) t=linePt x t+4:=by
        simp only [ActualDLVerticalMeasure.line,linePt]
        push_cast
        ring
      rw [he]
    have hαd:DifferentiableOn ℝ α.extend Ipar:=A₀.gd.congr (fun t ht=>(hα t ht).1)
    have hαi:InjOn α.extend Ipar:=by
      intro s hs' t ht heq
      rw [(hα s hs').1,(hα t ht).1] at heq
      have he':targetLeaf q x s=targetLeaf q x t:=(hα s hs').2.symm.trans
        ((congrArg ι heq).trans (hα t ht).2)
      have hLine (r:ℝ)(hr:r∈Ipar):linePt x r∈Bx (W-4):=by
        change (linePt x r).re∈Ioo 0 (W-4)∧(linePt x r).im∈Ipar
        simpa only [linePt_re,linePt_im] using And.intro hx hr
      have hz:=hqi (hLine s hs') (hLine t ht) he' 
      simpa only [linePt_im] using congrArg Complex.im hz
    obtain ⟨δ₁,δ₂,hS₁,hS₂,hA₁,hA₂⟩:=
      actual_horizontal_wave_two_slots hU hK hTc hKT A B C RA RB E Jd Jm Ji Je JImage hTop
        hRegions hD hDm Fd Rd Fm Rm FR RF Fp νm νL H.base.order S₁ S₂ α hp hr hαd hαi hPath
        hηc hηm hηEq (H.base.Xmem hs).2.le (H.base.Ymem hs).1.le
        (H.base.Xlim _ hs) (H.base.Ylim _ hs)
    have hEq:smoothCurve α.extend hαd.continuousOn=smoothCurve A₀.g A₀.gd.continuousOn:=
      smoothCurve_eqOn (fun t ht=>(hα t ht).1)
    exact ⟨δ₁,δ₂,hEq ▸ hS₁,hEq ▸ hS₂,hA₁,hA₂⟩
  · have hDW:0≤2*(D:ℝ)*C.h⁻¹:=by positivity
    have hm:0≤(m:ℝ):=by positivity
    linarith

end GeneralMultibrot.ActualDLRealAttachment

/- The actual different-island path family in a sewn filled
surface has width at most the true original refined peripheral
annulus. W3 is used in the correct direction, from the chosen
round lift to the sewn paths. W4 uses the newly derived
UNIVALENT annular transport to the original peripheral end.
No reversed immersion inequality or global finite-degree
bound for the sewn projection is used. -/
module
public import GeneralMultibrot.ActualDLSewnAnnularEmbedding
public import GeneralMultibrot.ActualDLFilledCrossingWidth
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualDLSewnAnnularEmbedding GeneralMultibrot.ActualDLSewnInjectiveEndTransport
open GeneralMultibrot.ActualDLSewnFiberSeparator
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ActualDLSmoothPullback
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLSewnGlobalCrossingWidth
set_option maxHeartbeats 3200000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Literal smooth crossing lifts in a pair of already matched
peripheral charts, with the original physical path retained.
The terminal global endpoint must belong to another excluded
compact hole. -/
theorem actual_sewn_global_crossing_lift {Y K Y' K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    {F:ℂ→ℂ}{q:ℂ}(HF:ContinuousAt F q)
    (E:EndTransport A.P B.P F A.h B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (roundAnnulus A.h))
    (hJ:∀z∈S A.h,J (annularExp (-Complex.I*z))=B.J (annularExp (-Complex.I*E.T z)))
    {p:ℂ}(Γ:Path p q)(hp:p∈K)(hqK:F q∉K')(hqY:F q∉Y')
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈Y):
    ∃(v:ℝ→ℂ)(vd:DifferentiableOn ℝ v Ipar)(vm:MapsTo v Ipar (roundAnnulus A.h)),
      (∀t∈Ipar,A.Q (A.J (v t))=Γ.extend t)∧
      MapsTo (J∘v) Ipar B.D∧
      Tendsto (J∘v) (𝓝[>] (0:ℝ)) (𝓝ˢ B.C)∧
      ∀D:Set ℂ,IsCompact D→D⊆B.D→∀ᶠ t:ℝ in 𝓝[<] 1,(J∘v) t∉D:=by
  obtain ⟨R⟩:=actual_ordinary_reflected_log A.ext hYK A.U
  obtain ⟨a,ha,hPhase⟩:=actual_completed_gap_start_phase A.ext hK Γ hp (fun t ht=>hYK (hΓ t ht))
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere ha
  have Γm:MapsTo Γ.extend Ipar Y:=by
    intro t ht
    rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht
  obtain ⟨ζ,ζc,ζm,ζP,ζ0⟩:=actual_fine_gap_lift_from_ordinary_mark A.ext hY hYK A.U.af R x
    Γd.continuousOn Γm (hx.symm ▸ hPhase)
  have ζd:=actual_chosen_AF_lift_smooth A.U.af Γd ζc ζm ζP
  let u:ℝ→ℂ:=fun t=>-Complex.I*ζ t
  have ud:DifferentiableOn ℝ u Ipar:=ζd.const_mul _
  have um:MapsTo u Ipar (verticalStrip A.h):=fun t ht=>rotate_to_vertical (ζm ht)
  let v:=annularExp∘u
  have vd:DifferentiableOn ℝ v Ipar:=((show DifferentiableOn ℂ annularExp univ from
    fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt).restrictScalars ℝ).comp ud (mapsTo_univ _ _)
  have vm:MapsTo v Ipar (roundAnnulus A.h):=fun t ht=>annularExp_maps (um ht)
  have hEq:∀t∈Ipar,A.Q (A.J (v t))=Γ.extend t:=by
    intro t ht
    change A.Q (A.J (annularExp (u t)))=Γ.extend t
    rw[A.Jproj _ (um ht),show Complex.I*u t=ζ t by dsimp[u];linear_combination (-ζ t)*I_sq,ζP t ht]
  let w:ℝ→ℂ:=fun t=>-Complex.I*E.T (ζ t)
  have wm:MapsTo w Ipar (verticalStrip B.h):=fun t ht=>rotate_to_vertical (E.m (ζm ht))
  have hV(t:ℝ)(ht:t∈Ipar):J (v t)=B.J (annularExp (w t)):=hJ _ (ζm ht)
  have hBm:MapsTo (J∘v) Ipar B.D:=by
    intro t ht
    change J (v t)∈B.D
    rw[hV t ht];exact (B.Jbij.mapsTo (annularExp_maps (wm ht))).1
  have hProj(t:ℝ)(ht:t∈Ipar):B.Q ((J∘v) t)=F (Γ.extend t):=by
    change B.Q (J (v t))=F (Γ.extend t)
    rw[hV t ht,B.Jproj _ (wm ht),show Complex.I*w t=E.T (ζ t) by dsimp[w];linear_combination (-E.T (ζ t))*I_sq,
      E.c _ (ζm ht),ζP t ht]
  have hStart:Tendsto (J∘v) (𝓝[>] (0:ℝ)) (𝓝ˢ B.C):=by
    intro O hO
    obtain ⟨ε,hε,hlo⟩:=B.low O hO
    have hζ:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S A.h] (x:ℂ)):=ζ0
    have hT: Tendsto (E.T∘ζ) (𝓝[>] (0:ℝ)) (𝓝 (E.k x:ℂ)):=(E.low x).comp hζ
    have hIm:∀ᶠ t:ℝ in 𝓝[>] 0,(E.T (ζ t)).im<ε:=
      (continuous_im.continuousAt.tendsto.comp hT).eventually (Iio_mem_nhds (by simpa using hε))
    change ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(J∘v) t∈O
    filter_upwards [hIm,Ioo_mem_nhdsGT one_pos] with t ht htI
    change J (v t)∈O
    rw[hV t htI]
    exact hlo _ (wm htI) (by simpa [w,mul_re] using ht)
  refine ⟨v,vd,vm,hEq,hBm,hStart,?_⟩
  intro D hDc hDD
  by_contra! hNot
  obtain ⟨z,hz,hCl⟩:=hDc.exists_mapClusterPt_of_frequently (l:=𝓝[<] (1:ℝ)) (f:=J∘v) hNot
  have hzD:=hDD hz
  have hProjCl:=MapClusterPt.continuousAt_comp
    (B.Qdiff.continuousOn.continuousAt (B.Dopen.mem_nhds hzD)) hCl
  have hLim:Tendsto (B.Q∘J∘v) (𝓝[<] (1:ℝ)) (𝓝 (F q)):=by
    have hΓlim:Tendsto Γ.extend (𝓝[<] (1:ℝ)) (𝓝 q):=by
      simpa using (Γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    exact (HF.tendsto.comp hΓlim).congr' ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono
      fun t ht=>(hProj t ht).symm)
  have hQz:B.Q z=F q:=eq_of_nhds_neBot (hProjCl.clusterPt.mono hLim)
  by_cases h:z∈B.C
  · exact hqK (hQz ▸ B.Qcap.mapsTo h)
  · exact hqY (hQz ▸ B.exterior ⟨hzD,h⟩)

/-- Correct W3+degree-one W4 comparison of the literal smooth
physical different-hole crossing family. -/
theorem actual_sewn_global_crossing_width {Y K Y' K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    (hK'c:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
    {F:ℂ→ℂ}(E:EndTransport A.P B.P F A.h B.h)(hEi:InjOn E.T (S A.h))
    (Γs:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γs,∃(p q:ℂ)(Γ:Path p q)(Γd:DifferentiableOn ℝ Γ.extend Ipar),
      p∈K∧ContinuousAt F q∧F q∉K'∧F q∉Y'∧(∀t∈Ioo (0:I) 1,Γ t∈Y)∧γ=smoothCurve Γ.extend Γd.continuousOn):
    width volume Γs≤(ENNReal.ofReal B.h)⁻¹:=by
  obtain ⟨J,Jd,Ji,Jm,hJ⟩:=actual_univalent_end_annular_embedding B A.U.af.h_pos E hEi
  obtain ⟨C,hC⟩:=actual_filled_cap_ring_coordinates B hK'c hK'f hK'n
  have Jn:∀z∈roundAnnulus A.h,deriv J z≠0:=fun z hz=>TauCeti.deriv_ne_zero_of_injOn Jd (roundAnnulus_open _) Ji hz
  let H:=A.Q∘A.J
  have Hd:DifferentiableOn ℂ H (roundAnnulus A.h):=A.Qdiff.comp A.Jdiff (A.Jbij.mapsTo.mono_right sdiff_subset)
  have Hn:∀z∈roundAnnulus A.h,deriv H z≠0:=by
    intro z hz
    rw[((A.Qdiff.differentiableAt (A.Dopen.mem_nhds (A.Jbij.mapsTo hz).1)).hasDerivAt.comp z
      (A.Jdiff.differentiableAt ((roundAnnulus_open _).mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (A.Qregular _ (A.Jbij.mapsTo hz).1) (TauCeti.deriv_ne_zero_of_injOn A.Jdiff (roundAnnulus_open _) A.Jbij.injOn hz)
  let G:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar B.D∧γ=smoothCurve g gd.continuousOn∧
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ B.C)∧
    ∀D:Set ℂ,IsCompact D→D⊆B.D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉D}
  let Δ:Set (Curve Ipar ℂ):={γ|∃(v:ℝ→ℂ)(vd:DifferentiableOn ℝ v Ipar)(vm:MapsTo v Ipar (roundAnnulus A.h)),
    γ=smoothCurve v vd.continuousOn∧smoothCurve (J∘v) (Jd.continuousOn.comp vd.continuousOn vm)∈G}
  have hW3:width volume Γs≤width volume Δ:=by
    apply actual_smooth_lift_width_lower (roundAnnulus_open _) Hd Hn
    intro γ hγ
    obtain ⟨p,q,Γ,Γd,hp,hFc,hqK,hqY,hΓ',rfl⟩:=hΓ γ hγ
    obtain ⟨v,vd,vm,hEq,hBm,hStart,hEsc⟩:=actual_sewn_global_crossing_lift A B hY hYK hK hFc E Jd hJ Γ hp hqK hqY Γd hΓ'
    refine ⟨v,vd,vm,⟨v,vd,vm,rfl,?_⟩,smoothCurve_eqOn (fun t ht=>(hEq t ht).symm)⟩
    exact ⟨J∘v,(Jd.restrictScalars ℝ).comp vd vm,hBm,rfl,hStart,hEsc⟩
  have hJi:Injective (fun z:roundAnnulus A.h=>J z):=fun z w he=>Subtype.ext (Ji z.2 w.2 he)
  have hCard(b:ℂ):((fun z:roundAnnulus A.h=>J z)⁻¹' {b}).encard≤1:=Set.encard_le_one_iff.2
    (fun z w hz hw=>hJi (hz.trans hw.symm))
  have hW4:=actual_smooth_pullback_width (roundAnnulus_open _) Jd Jn 1 (by norm_num) hCard Δ G (fun _ h=>h)
  refine hW3.trans ?_
  have hUp:=actual_escaping_family_ring_width B.Dopen B.Dbounded.isCompact_closure B.Ccompact B.CD C G (fun _ h=>h)
  rw[hC] at hUp
  have hW4':width volume Δ≤width volume G:=by simpa using hW4
  exact hW4'.trans hUp

end GeneralMultibrot.ActualDLSewnGlobalCrossingWidth

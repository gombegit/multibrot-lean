/-
DL5 through a true finite-degree return cover. The chosen source
annular strip is conformally identified with the target strip,
whose real deck period is the literal physical covering degree.
The same selected physical excursion then satisfies the exact
analytic ArcLift interface, including simplicity-based finite span.
-/
module
public import GeneralMultibrot.ActualDLPhysicalCrossing
public import GeneralMultibrot.ActualDLWaveArcAssembly
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLEmbeddedCore (add_real_strip)
open GeneralMultibrot.ActualDLCrossing
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Actual projected annular cover in target strip coordinates
with complete real deck Dℤ. -/
theorem actual_return_projection_deck {U T:Set ℂ}(B:RingCoordinates U T){h:ℝ}
    {F R:ℂ→ℂ}{D:ℕ}(Dd:0<D)
    (Fd:DifferentiableOn ℂ F (S B.h))(Rd:DifferentiableOn ℂ R (S h))
    (Fm:MapsTo F (S B.h) (S h))(Rm:MapsTo R (S h) (S B.h))
    (FR:∀z∈S h,F (R z)=z)(RF:∀z∈S B.h,R (F z)=z)
    (Fp:∀z∈S B.h,F (z+1)=F z+(D:ℂ)):
    DifferentiableOn ℂ (B.P∘R) (S h)∧
      (∀z∈S h,deriv (B.P∘R) z≠0)∧
      (∀z∈S h,(B.P∘R) (z+(D:ℂ))=(B.P∘R) z)∧
      ∀z∈S h,∀w∈S h,(B.P∘R) z=(B.P∘R) w→∃n:ℤ,w=z+((n*(D:ℤ):ℤ):ℂ):=by
  have Pd:=B.chart.af.diff.comp Rd Rm
  have Ri:InjOn R (S h):=fun z hz w hw he=>by rw [←FR _ hz,←FR _ hw,he]
  have hRder:∀z∈S h,deriv R z≠0:=fun z hz=>GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn
    (isOpen_S _) Rd Ri hz
  have hPn:∀z∈S h,deriv (B.P∘R) z≠0:=by
    intro z hz
    rw [((B.chart.af.diff.differentiableAt ((isOpen_S _).mem_nhds (Rm hz))).hasDerivAt.comp z
      (Rd.differentiableAt ((isOpen_S _).mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (B.chart.af.deriv_ne _ (Rm hz)) (hRder _ hz)
  have hFp:∀z∈S B.h,F (z+1)=F z+((D:ℤ):ℂ):=by simpa using Fp
  have RP:∀z∈S h,R (z+((D:ℤ):ℂ))=R z+1:=
    actual_peripheral_reverse_deck Fm Rm RF FR hFp
  refine ⟨Pd,hPn,?_ ,?_⟩
  · intro z hz
    change B.P (R (z+(D:ℂ)))=B.P (R z)
    rw [show (D:ℂ)=((D:ℤ):ℂ) by simp,RP _ hz,B.chart.af.period _ (Rm hz)]
  · intro z hz w hw he
    obtain ⟨n,hn⟩:=B.fibers _ (Rm hz) _ (Rm hw) he
    have hFn:=actual_peripheral_lift_int_shift hFp (R z) (Rm hz) n
    refine ⟨n,?_⟩
    rw [←FR _ hw,hn,hFn,FR _ hz]
    push_cast
    ring

/-- Actual proper marked ArcLift from the same physical crossing,
after exact common-side calibration through the return. The span
bound is proved from simplicity of the original physical path and
actual degree-D deck, not postulated. -/
theorem actual_return_arc_lift_from_crossing {U K T:Set ℂ}
    {A:RingCoordinates U K}{B:RingCoordinates U T}
    {b:ℝ→ℝ}{u v:ℝ}{g:ℝ→ℂ}(hgd:DifferentiableOn ℝ g Ipar)(hgm:MapsTo g Ipar (S A.h))
    (hSimple:InjOn (A.P∘g) Ipar)(W:PhysicalCrossingWitness A B b u v g)
    {h:ℝ}{F R:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)
    (Fd:DifferentiableOn ℂ F (S B.h))(Rd:DifferentiableOn ℂ R (S h))
    (Fm:MapsTo F (S B.h) (S h))(Rm:MapsTo R (S h) (S B.h))
    (FR:∀z∈S h,F (R z)=z)(RF:∀z∈S B.h,R (F z)=z)
    (Fp:∀z∈S B.h,F (z+1)=F z+(D:ℂ))
    {ν:ℝ→ℝ}(νm:StrictMono ν)
    (νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {a c:ℝ}(hac:a<c){j:ℤ}
    (hCal:∀z∈Ioo a c,∃w∈Ioo u v,ν (b w)=z+(j:ℝ)):
    ∃ δ:Curve Ipar ℂ,
      Subcurve (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp hgd.continuousOn hgm)) δ∧
      Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp Rd Rm) j) a c m δ):=by
  obtain ⟨Pd,Pn,Pdeck,_⟩:=actual_return_projection_deck B hD Fd Rd Fm Rm FR RF Fp
  let P:=B.P∘R
  let ζ:ℝ→ℂ:=fun t=>F (W.ζ t)-(j:ℂ)
  have ζd:DifferentiableOn ℝ ζ Ipar:=((Fd.restrictScalars ℝ).comp W.ζd W.ζm).sub_const _
  have ζm:MapsTo ζ Ipar (S h):=fun t ht=>by
    simpa [ζ,sub_eq_add_neg,S] using add_real_strip (Fm (W.ζm ht)) (-(j:ℝ))
  let x:=ν W.a-(j:ℝ)
  let y:=ν W.c-(j:ℝ)
  have hLo:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    have hL:Tendsto W.ζ (𝓝[>] (0:ℝ)) (𝓝[S B.h] (W.a:ℂ)):=tendsto_nhdsWithin_iff.mpr
      ⟨W.start,(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun t ht=>W.ζm ht⟩
    simpa [ζ,x] using ((νL W.a).comp hL).sub_const (j:ℂ)
  have hHi:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
    have hL:Tendsto W.ζ (𝓝[<] (1:ℝ)) (𝓝[S B.h] (W.c:ℂ)):=tendsto_nhdsWithin_iff.mpr
      ⟨W.finish,(show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono fun t ht=>W.ζm ht⟩
    simpa [ζ,y] using ((νL W.c).comp hL).sub_const (j:ℂ)
  have hOrder:∀z∈Ioo a c,x≤z∧z≤y:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hCal z hz
    have ho:=W.side w hw
    have h1:=νm.monotone ho.1
    have h2:=νm.monotone ho.2
    rw [he] at h1 h2
    exact ⟨by dsimp [x];linarith,by dsimp [y];linarith⟩
  have hxa:x≤a:=by
    by_contra! hx
    let z:ℝ:=(a+min x c)/2
    have hm:a<min x c:=lt_min hx hac
    have hz:z∈Ioo a c:=⟨by dsimp [z];linarith,by dsimp [z];linarith [min_le_right x c]⟩
    have he:=(hOrder z hz).1
    dsimp [z] at he
    linarith [min_le_left x c]
  have hyc:c≤y:=by
    by_contra! hy
    let z:ℝ:=(max a y+c)/2
    have hm:max a y<c:=max_lt hac hy
    have hz:z∈Ioo a c:=⟨by dsimp [z];linarith [le_max_left a y],by dsimp [z];linarith⟩
    have he:=(hOrder z hz).2
    dsimp [z] at he
    linarith [le_max_right a y]
  let P':=shiftProj P j
  have hEq:∀t∈Ipar,P' (ζ t)=B.P (W.ζ t):=by
    intro t ht
    change B.P (R (F (W.ζ t)-(j:ℂ)+(j:ℂ)))=_
    rw [sub_add_cancel,RF _ (W.ζm ht)]
  have hDeck:∀z∈S h,P' (z+((D:ℝ):ℂ))=P' z:=by
    intro z hz
    have hzj:z+(j:ℂ)∈S h:=by simpa using CanonicalIdeal.add_mem hz j
    change P (z+((D:ℝ):ℂ)+(j:ℂ))=P (z+(j:ℂ))
    rw [show z+((D:ℝ):ℂ)+(j:ℂ)=z+(j:ℂ)+(D:ℂ) by push_cast;ring]
    exact Pdeck _ hzj
  have hInj:InjOn (P'∘ζ) Ipar:=by
    intro s hs t ht he
    change P' (ζ s)=P' (ζ t) at he
    rw [hEq _ hs,hEq _ ht,W.eq _ hs,W.eq _ ht] at he
    have hm(r:ℝ)(hr:r∈Ipar):W.s+r*(W.t-W.s)∈Ipar:=by
      have h1:=mul_pos hr.1 (sub_pos.mpr W.st)
      have h2:=mul_lt_of_lt_one_left (sub_pos.mpr W.st) hr.2
      exact ⟨by linarith [W.s0],by linarith [W.t1]⟩
    have he':=hSimple (hm s hs) (hm t ht) he
    exact mul_right_cancel₀ (sub_ne_zero.mpr W.st.ne') (add_left_cancel he')
  let α:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) ζd.continuousOn hLo hHi
  have hA(t:I)(ht:t∈Ioo (0:I) 1):α t=ζ t:=by
    rw [show α t=ζ (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  have hSpan:=actual_simple_projected_arc_span (show 0<(D:ℝ) by exact_mod_cast hD)
    (hxa.trans_lt (hac.trans_le hyc)) hDeck α (fun t ht=>by rw [hA _ ht];exact ζm ht)
    (fun s hs t ht he=>Subtype.ext (hInj hs ht (by simpa [Function.comp_def,hA _ hs,hA _ ht] using he)))
  let δ:=smoothCurve (B.P∘W.ζ) (B.chart.af.diff.continuousOn.comp W.ζd.continuousOn W.ζm)
  have he:δ=smoothCurve (P'∘ζ) ((shiftProj_diff Pd j).continuousOn.comp ζd.continuousOn ζm):=
    smoothCurve_eqOn (fun t ht=>(hEq t ht).symm)
  refine ⟨δ,W.subcurve hgd hgm,⟨?_⟩⟩
  exact ⟨ζ,ζd,ζm,he,x,y,hxa,hyc,hSpan.trans hDm,hLo,hHi⟩

end GeneralMultibrot.ActualDLRealAttachment

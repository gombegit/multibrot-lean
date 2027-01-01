/-
True finite physical intersections of analytic Jordan contours with
the harmonic straight foliation of another actual annulus. The
lifted real angular coordinate is globally real analytic and
nonconstant; real-analytic isolated zeros give every finite leaf
contact and the finite exceptional tangency phase set.
-/
module
public import GeneralMultibrot.ActualAnalyticRingLevel
public import GeneralMultibrot.TauCeti.Analysis.Analytic.IsolatedZeros

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
namespace GeneralMultibrot.ActualHarmonicContourContacts
set_option maxHeartbeats 6000000

structure AnalyticContour (curve:ℝ→ℂ):Prop where
  analytic:∀t:ℝ,AnalyticAt ℝ curve t
  periodic:∀t:ℝ,curve (t+1)=curve t
  injective:InjOn curve (Ico 0 1)
  regular:∀t:ℝ,deriv curve t≠0

theorem actual_level_is_analytic_contour {U K:Set ℂ} (C:RingCoordinates U K)
    (M:MarkedRingHeight C) {s:ℝ} (hs:0<s) (hs1:s<1):
    AnalyticContour (levelCurve C s):=by
  obtain ⟨_,_,hReg,hPer,hInj,_,_⟩:=actual_level_curve_geometry C M hs hs1
  refine ⟨?_,hPer,hInj,hReg⟩
  intro t
  let z:ℂ:=(t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I
  have hz:z∈S C.h:=by
    have hh:=C.chart.af.h_pos
    have h0:0<s*C.h:=mul_pos hs hh
    have h1:s*C.h<C.h:=by nlinarith [mul_pos hh (sub_pos.mpr hs1)]
    simpa [z,S] using And.intro h0 h1
  have hA:AnalyticAt ℂ C.P z:=C.chart.af.diff.analyticAt ((isOpen_S _).mem_nhds hz)
  have hG:AnalyticAt ℝ (fun t:ℝ=>(t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I) t:=
    (Complex.ofRealCLM.analyticAt t).add analyticAt_const
  have hAr:AnalyticAt ℝ C.P ((t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I):=hA.restrictScalars
  change AnalyticAt ℝ (C.P∘(fun t:ℝ=>(t:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I)) t
  exact AnalyticAt.comp (f:=fun y:ℝ=>(y:ℂ)+((s*C.h:ℝ):ℂ)*Complex.I) hAr hG

/-- Actual analytic lift of a real analytic contour on the whole
line, using genuine covering and local holomorphic inverse charts. -/
theorem actual_AF_real_analytic_line_lift {Y:Set ℂ} (hY:IsOpen Y) {P:ℂ→ℂ}
    {h:ℝ} {N:Filter ℂ} (A:AF Y N P h)
    {g:ℝ→ℂ} (hga:∀t:ℝ,AnalyticAt ℝ g t) (hgm:MapsTo g univ Y):
    ∃ζ:ℝ→ℂ,(∀t:ℝ,AnalyticAt ℝ ζ t)∧(∀t:ℝ,ζ t∈S h)∧∀t:ℝ,P (ζ t)=g t:=by
  have gc:Continuous g:=continuous_iff_continuousAt.mpr fun t=>(hga t).continuousAt
  let f:C(ℝ,Y):=⟨fun t=>⟨g t,hgm (mem_univ t)⟩,gc.subtype_mk _⟩
  obtain ⟨z0,hz0,he0⟩:=A.surj (g 0) (hgm (mem_univ 0))
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=(A.actual_cover hY).existsUnique_continuousMap_lifts f 0
    (⟨z0,hz0⟩:S h) (Subtype.ext he0)
  let ζ:ℝ→ℂ:=fun t=>L t
  have ζc:Continuous ζ:=continuous_subtype_val.comp L.continuous
  have ζm(t:ℝ):ζ t∈S h:=(L t).2
  have ζP(t:ℝ):P (ζ t)=g t:=congrArg Subtype.val (congrFun hL t)
  refine ⟨ζ,?_,ζm,ζP⟩
  intro t
  obtain ⟨r,hr,hrY⟩:=Metric.isOpen_iff.mp hY (g t) (hgm (mem_univ t))
  obtain ⟨B,Bd,Bm,BP,B0⟩:=A.lift (ball (g t) r) isOpen_ball (convex_ball _ _)
    id differentiableOn_id hrY (g t) (mem_ball_self hr) (ζ t) (ζm t) (ζP t)
  have hBa:AnalyticAt ℝ B (g t):=(Bd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))).restrictScalars
  have hA':AnalyticAt ℝ (B∘g) t:=hBa.comp (hga t)
  have hd:HasStrictDerivAt P (deriv P (ζ t)) (ζ t):=
    (A.diff.analyticAt ((isOpen_S h).mem_nhds (ζm t))).hasStrictDerivAt
  have nn:=A.deriv_ne _ (ζm t)
  let J:=(hd.hasStrictFDerivAt_equiv nn).toOpenPartialHomeomorph P
  have hJ:ζ t∈J.source:=(hd.hasStrictFDerivAt_equiv nn).mem_toOpenPartialHomeomorph_source
  have hBC:ContinuousAt (B∘g) t:=(Bd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp gc.continuousAt
  have he:(B∘g) t=ζ t:=B0
  have hBB:∀ᶠ v in 𝓝 t,(B∘g) v∈J.source:=hBC.eventually (he.symm ▸ J.open_source.mem_nhds hJ)
  have hZ:∀ᶠ v in 𝓝 t,ζ v∈J.source:=ζc.continuousAt.eventually (J.open_source.mem_nhds hJ)
  have hball:∀ᶠ v in 𝓝 t,g v∈ball (g t) r:=gc.continuousAt.eventually (ball_mem_nhds _ hr)
  have hEq:B∘g=ᶠ[𝓝 t]ζ:=by
    filter_upwards [hBB,hZ,hball] with v hvB hvZ hvBall
    refine J.injOn hvB hvZ ?_
    change P (B (g v))=P (ζ v)
    rw [BP _ hvBall,ζP]
    rfl
  exact (analyticAt_congr hEq).1 hA'

/-- A continuous real coordinate cannot parametrize a simple
closed contour in a line. This excludes an identically radial
contour without appealing to any transversality assumption. -/
theorem closed_simple_real_not_possible {q:ℝ→ℝ}
    (qc:Continuous q) (hclose:q 0=q 1) (hInj:InjOn q (Ico 0 1)):False:=by
  have hne:q 0≠q (1/2):=fun e=>by have h:=hInj (by norm_num) (by norm_num) e;norm_num at h
  let y:ℝ:=(q 0+q (1/2))/2
  have hLeft:∃t∈Ioo (0:ℝ) (1/2),q t=y:=by
    have H:IsPreconnected (Icc (0:ℝ) (1/2)):=(convex_Icc _ _).isPreconnected
    have h0:(0:ℝ)∈Icc 0 (1/2):=by norm_num
    have h1:(1/2:ℝ)∈Icc 0 (1/2):=by norm_num
    have hEx:∃t∈Icc (0:ℝ) (1/2),q t=y:=by
      rcases lt_or_gt_of_ne hne with h|h
      · exact H.intermediate_value h0 h1 qc.continuousOn ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩
      · exact H.intermediate_value h1 h0 qc.continuousOn ⟨by dsimp [y];linarith,by dsimp [y];linarith⟩
    obtain ⟨t,ht,he⟩:=hEx
    have ht0:t≠0:=by intro hh;rw [hh] at he;dsimp [y] at he;exact hne (by linarith)
    have ht1:t≠1/2:=by intro hh;rw [hh] at he;dsimp [y] at he;exact hne (by linarith)
    exact ⟨t,⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩,he⟩
  have hRight:∃t∈Ioo (1/2:ℝ) 1,q t=y:=by
    have H:IsPreconnected (Icc (1/2:ℝ) 1):=(convex_Icc _ _).isPreconnected
    have h0:(1/2:ℝ)∈Icc (1/2) 1:=by norm_num
    have h1:(1:ℝ)∈Icc (1/2) 1:=by norm_num
    have hEx:∃t∈Icc (1/2:ℝ) 1,q t=y:=by
      rcases lt_or_gt_of_ne hne with h|h
      · apply H.intermediate_value h1 h0 qc.continuousOn
        rw [←hclose];dsimp [y];constructor <;> linarith
      · apply H.intermediate_value h0 h1 qc.continuousOn
        rw [←hclose];dsimp [y];constructor <;> linarith
    obtain ⟨t,ht,he⟩:=hEx
    have ht0:t≠1/2:=by intro hh;rw [hh] at he;dsimp [y] at he;exact hne (by linarith)
    have ht1:t≠1:=by intro hh;rw [hh,←hclose] at he;dsimp [y] at he;exact hne (by linarith)
    exact ⟨t,⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩,he⟩
  obtain ⟨t,ht,hyt⟩:=hLeft
  obtain ⟨v,hv,hyv⟩:=hRight
  have htv:t=v:=hInj ⟨ht.1.le,by linarith [ht.2]⟩ ⟨by linarith [hv.1],hv.2⟩ (hyt.trans hyv.symm)
  linarith [ht.2,hv.1]

/-- For an actual simple closed analytic contour in the annulus,
its real lifted coordinate is nonconstant. -/
theorem actual_contour_angular_coordinate_nonconstant {U K:Set ℂ} (C:RingCoordinates U K)
    {curve ζ:ℝ→ℂ} (A:AnalyticContour curve) (ζc:Continuous ζ)
    (ζm:∀t:ℝ,ζ t∈S C.h) (ζP:∀t:ℝ,C.P (ζ t)=curve t):
    ∃t v:ℝ,(ζ t).re≠(ζ v).re:=by
  by_contra! h
  have h01:curve 0=curve 1:=by simpa using (A.periodic 0).symm
  obtain ⟨n,hn⟩:=C.fibers _ (ζm 0) _ (ζm 1) (by rw [ζP,ζP,h01])
  have hEq:n=0:=by
    have he:=congrArg Complex.re hn
    have his:=h 0 1
    simp at he
    exact_mod_cast (show (n:ℝ)=0 by linarith)
  have hζEq:ζ 0=ζ 1:=by simpa [hEq] using hn.symm
  let q:ℝ→ℝ:=fun t=>(ζ t).im
  have qc:Continuous q:=continuous_im.comp ζc
  have qInj:InjOn q (Ico 0 1):=by
    intro t ht v hv he
    have hz:ζ t=ζ v:=Complex.ext (h t v) he
    exact A.injective ht hv (by rw [←ζP,←ζP,hz])
  exact closed_simple_real_not_possible qc (congrArg Complex.im hζEq) qInj

/-- Finite angular contacts of an actual analytic Jordan contour
with any actual straight leaf (including tangencies). The finite
critical angles are separately extracted from derivative zeros. -/
theorem actual_angular_contact_times_finite {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K)
    (C:RingCoordinates U K) {curve:ℝ→ℂ} (A:AnalyticContour curve)
    (hMap:MapsTo curve univ (U\K)):
    ∃ζ:ℝ→ℂ,(∀t:ℝ,AnalyticAt ℝ ζ t)∧(∀t:ℝ,ζ t∈S C.h)∧
      (∀t:ℝ,C.P (ζ t)=curve t)∧
      (∀x:ℝ,{t∈Icc (0:ℝ) 1|∃n:ℤ,(ζ t).re=x+(n:ℝ)}.Finite)∧
      {t∈Icc (0:ℝ) 1|deriv (fun v:ℝ=>(ζ v).re) t=0}.Finite:=by
  obtain ⟨ζ,ζa,ζm,ζP⟩:=actual_AF_real_analytic_line_lift (hU.sdiff hK.isClosed) C.chart.af A.analytic hMap
  let q:ℝ→ℝ:=fun t=>(ζ t).re
  have qa(t:ℝ):AnalyticAt ℝ q t:=(Complex.reCLM.analyticAt _).comp (ζa t)
  have qc:Continuous q:=continuous_iff_continuousAt.mpr fun t=>(qa t).continuousAt
  have ζc:Continuous ζ:=continuous_iff_continuousAt.mpr fun t=>(ζa t).continuousAt
  obtain ⟨a,b,hab⟩:=actual_contour_angular_coordinate_nonconstant C A ζc ζm ζP
  have qne:∃a b,q a≠q b:=⟨a,b,hab⟩
  refine ⟨ζ,ζa,ζm,ζP,?_,?_⟩
  · intro x
    have hFin(v:ℝ):{t∈Icc (0:ℝ) 1|q t=v}.Finite:=by
      obtain ⟨a,ha⟩:∃a:ℝ,q a-v≠0:=by
        by_contra! he
        exact hab (by have h1:=he a;have h2:=he b;dsimp [q] at *;linarith)
      have hA:AnalyticOnNhd ℝ (fun t=>q t-v) univ:=fun t _=>(qa t).sub analyticAt_const
      have hh:=AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hA isPreconnected_univ
        (mem_univ a) ha isCompact_Icc (subset_univ (Icc (0:ℝ) 1))
      exact hh.subset (fun t ht=>⟨ht.1,sub_eq_zero.mpr ht.2⟩)
    obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.mp (isCompact_Icc.image qc).isBounded
    let N:Finset ℤ:=Finset.Icc ⌊-B-x⌋ ⌈B-x⌉
    have hN(t:ℝ)(ht:t∈Icc 0 1)(n:ℤ)(hn:q t=x+(n:ℝ)):n∈N:=by
      have hh:=hB _ (mem_image_of_mem q ht)
      rw [Real.norm_eq_abs] at hh
      have hL: -B≤q t:=(abs_le.mp hh).1
      have hR:q t≤B:=(abs_le.mp hh).2
      refine Finset.mem_Icc.2 ⟨?_,?_⟩
      · exact_mod_cast ((Int.floor_le (-B-x)).trans (show -B-x≤(n:ℝ) by linarith))
      · exact_mod_cast ((show (n:ℝ)≤B-x by linarith).trans (Int.le_ceil (B-x)))
    refine (Set.Finite.biUnion N.finite_toSet (fun n hn=>hFin (x+(n:ℝ)))).subset ?_
    rintro t ⟨ht,n,hn⟩
    exact mem_iUnion₂.2 ⟨n,hN t ht n hn,ht,hn⟩
  · obtain ⟨a,ha⟩:∃a:ℝ,deriv q a≠0:=by
      by_contra! h
      exact hab (is_const_of_deriv_eq_zero (fun t=>(qa t).differentiableAt) h a b)
    have hA:AnalyticOnNhd ℝ (deriv q) univ:=fun t _=>(qa t).deriv
    exact AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hA isPreconnected_univ
      (mem_univ a) ha isCompact_Icc (subset_univ (Icc (0:ℝ) 1))

end GeneralMultibrot.ActualHarmonicContourContacts

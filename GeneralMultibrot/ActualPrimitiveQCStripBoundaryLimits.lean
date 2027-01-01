/- Full lower and upper limits of literal QC strip lifts, from the
actual round collar theorem and the connected fixed logarithmic
branch. No physical-hole boundary continuity occurs in this proof. -/
module
public import GeneralMultibrot.ActualPrimitiveRoundQCDescent
public import GeneralMultibrot.ActualPrimitiveQCRoundAnnulusBoundary
public import GeneralMultibrot.ActualPrimitiveStripLogBoundary
public import GeneralMultibrot.ActualPrimitiveDenseChartExtension
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
open GeneralMultibrot.ActualPrimitiveRoundQCDescent GeneralMultibrot.ActualPrimitiveQCRoundAnnulusBoundary
open GeneralMultibrot.ActualPrimitiveStripLogBoundary GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
set_option maxHeartbeats 3000000

/-- The literal strip closure is the true closed vertical band. -/
theorem closure_verticalStrip {h:ℝ}(hh:0<h):
    closure (verticalStrip h)={z:ℂ|0≤z.re∧z.re≤h}:=by
  change closure (Complex.re ⁻¹' Ioo 0 h)=Complex.re ⁻¹' Icc 0 h
  rw[Complex.closure_preimage_re,closure_Ioo hh.ne]

structure QCStripMap (h k κ:ℝ) (T:ℂ→ℂ) (e:ℤ):Prop where
  cont:ContinuousOn T (verticalStrip h)
  maps:MapsTo T (verticalStrip h) (verticalStrip k)
  deck:∀z∈verticalStrip h,∀n:ℤ,T (z+(n:ℂ)*I)=T z+((e*n:ℤ):ℂ)*I
  low:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(T z).re<ε
  up:∀ε>0,∃δ>0,∀z∈verticalStrip h,h-δ<z.re→k-ε<(T z).re
  germs:∀z∈verticalStrip h,HasLocalQC T z
  ratio:∀z∈verticalStrip h,DifferentiableAt ℝ T z∧dz T z≠0∧
    ‖dzbar T z/dz T z‖≤κ

theorem actual_QC_strip_lower_limit {h k κ:ℝ}(hh:0<h) (hk:0<k)
    (hκ:0≤κ) (hκ1:κ<1){T:ℂ→ℂ}{e:ℤ}(P:QCStripMap h k κ T e)
    {z:ℂ}(hz:z.re=0):
    ∃w:ℂ,w.re=0∧Tendsto T (𝓝[verticalStrip h]z) (𝓝 w):=by
  obtain ⟨G,Gm,Ge,Glow,Gloc,Grat⟩:=actual_QC_strip_round_descent hh hk
    P.cont P.maps P.deck P.low P.germs P.ratio
  let u:=annularExp z
  have hu:‖u‖=1:=by simp[u,annularExp,Complex.norm_exp,hz]
  obtain ⟨v,hv,hG⟩:=actual_QC_round_annulus_boundary hh
    (fun w hw=>(Gm hw).1) Glow hκ1 hκ
    (Eventually.of_forall (fun w hw=> (Grat w hw).2.2)) Gloc u hu
  have hExp:Tendsto annularExp (𝓝[verticalStrip h]z) (𝓝[roundAnnulus h]u):=
    tendsto_nhdsWithin_iff.2 ⟨(show Continuous annularExp from by unfold annularExp;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun x hx=>annularExp_maps hx⟩
  have hLim:Tendsto (annularExp∘T) (𝓝[verticalStrip h]z) (𝓝 v):=
    (hG.comp hExp).congr' (mem_of_superset self_mem_nhdsWithin fun x hx=>Ge x hx)
  have hzC:z∈closure (verticalStrip h):=by rw[closure_verticalStrip hh];exact ⟨hz.ge,hz.symm▸hh.le⟩
  obtain ⟨w,hw⟩:=actual_strip_lift_boundary_limit P.cont hzC (norm_ne_zero_iff.1 (by rw[hv];norm_num)) hLim
  have hEV:Tendsto (annularExp∘T) (𝓝[verticalStrip h]z) (𝓝 (annularExp w)):=
    (show Continuous annularExp from by unfold annularExp;fun_prop).continuousAt.tendsto.comp hw
  letI:(𝓝[verticalStrip h]z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hzC
  have he:annularExp w=v:=tendsto_nhds_unique hEV hLim
  have hwn:Real.exp (2*Real.pi*w.re)=1:=by
    simpa[annularExp,Complex.norm_exp] using (congrArg norm he).trans hv
  rw [Real.exp_eq_one_iff] at hwn
  have hw0:w.re=0:=(mul_eq_zero.mp hwn).resolve_left (by positivity:2*Real.pi≠0)
  exact ⟨w,hw0,hw⟩

/-- Reflection of both source and range across their opposite
boundary line, by holomorphic affine maps, converts upper to lower. -/
theorem actual_QC_strip_reversed {h k κ:ℝ}{T:ℂ→ℂ}{e:ℤ}(P:QCStripMap h k κ T e):
    QCStripMap h k κ (fun z=>(k:ℂ)-T ((h:ℂ)-z)) e:=by
  let A:ℂ→ℂ:=fun z=>(h:ℂ)-z
  let B:ℂ→ℂ:=fun z=>(k:ℂ)-z
  have hA:Differentiable ℂ A:=by unfold A;fun_prop
  have hB:Differentiable ℂ B:=by unfold B;fun_prop
  have hAm:MapsTo A (verticalStrip h) (verticalStrip h):=by
    intro z hz
    change 0<h-z.re∧h-z.re<h
    exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩
  have hBm:MapsTo B (verticalStrip k) (verticalStrip k):=by
    intro z hz
    change 0<k-z.re∧k-z.re<k
    exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩
  have hAloc:∀z:ℂ,HasLocalQC A z:=by
    intro z
    obtain ⟨β,hβ⟩:=GeneralMultibrot.RigidityLocalQC.qc_affine (neg_ne_zero.2 (one_ne_zero: (1:ℂ)≠0)) (h:ℂ)
    exact ⟨fun w=>-1*w+(h:ℂ),β,hβ,Eventually.of_forall (by intro;unfold A;ring)⟩
  have hBloc:∀z:ℂ,HasLocalQC B z:=by
    intro z
    obtain ⟨β,hβ⟩:=GeneralMultibrot.RigidityLocalQC.qc_affine (neg_ne_zero.2 (one_ne_zero: (1:ℂ)≠0)) (k:ℂ)
    exact ⟨fun w=>-1*w+(k:ℂ),β,hβ,Eventually.of_forall (by intro;unfold B;ring)⟩
  refine ⟨hB.continuous.continuousOn.comp (P.cont.comp hA.continuous.continuousOn hAm)
    (P.maps.comp hAm),hBm.comp (P.maps.comp hAm),?_,?_,?_,?_,?_⟩
  · intro z hz n
    change B (T (A (z+(n:ℂ)*I)))=B (T (A z))+((e*n:ℤ):ℂ)*I
    rw[show A (z+(n:ℂ)*I)=A z+((-n:ℤ):ℂ)*I by dsimp[A];push_cast;ring,
      P.deck _ (hAm hz) (-n)]
    dsimp[B];push_cast;ring
  · intro ε hε
    obtain ⟨δ,hδ,hUp⟩:=P.up ε hε
    refine ⟨δ,hδ,fun z hz hzr=>?_⟩
    have ht:=hUp _ (hAm hz) (by change h-δ<h-z.re;linarith)
    change k-(T (A z)).re<ε
    linarith
  · intro ε hε
    obtain ⟨δ,hδ,hLow⟩:=P.low ε hε
    refine ⟨δ,hδ,fun z hz hzr=>?_⟩
    have ht:=hLow _ (hAm hz) (by change h-z.re<δ;linarith)
    change k-ε<k-(T (A z)).re
    linarith
  · intro z hz
    have hTc:ContinuousAt T (A z):=P.cont.continuousAt ((strip_open h).mem_nhds (hAm hz))
    exact actual_local_QC_comp (hTc.comp hA.continuous.continuousAt)
      (actual_local_QC_comp hA.continuous.continuousAt (hAloc z) (P.germs _ (hAm hz)))
      (hBloc (T (A z)))
  · intro z hz
    have hRat:=P.ratio _ (hAm hz)
    have hAz:deriv A z≠0:=by unfold A;simp
    have hBz:deriv B (T (A z))≠0:=by unfold B;simp
    obtain ⟨hD,hDz,hR⟩:=actual_pointwise_conformal_ratio (hA z) (hB _) hRat.1 hAz hBz hRat.2.1
    exact ⟨hD,hDz,hR.trans_le hRat.2.2⟩

/-- The complete closure has genuine full limits at every point, not
just limits of radial subsequences. -/
theorem actual_QC_strip_all_boundary_limits {h k κ:ℝ}(hh:0<h) (hk:0<k)
    (hκ:0≤κ) (hκ1:κ<1){T:ℂ→ℂ}{e:ℤ}(P:QCStripMap h k κ T e):
    ∀z∈closure (verticalStrip h),∃w:ℂ,Tendsto T (𝓝[verticalStrip h]z) (𝓝 w)∧
      (z.re=0→w.re=0)∧(z.re=h→w.re=k):=by
  intro z hz
  have hzB:z∈{z:ℂ|0≤z.re∧z.re≤h}:=closure_verticalStrip hh▸hz
  by_cases h0:z.re=0
  · obtain ⟨w,hw,ht⟩:=actual_QC_strip_lower_limit hh hk hκ hκ1 P h0
    exact ⟨w,ht,fun _=>hw,fun he=>False.elim (hh.ne (h0.symm.trans he))⟩
  by_cases h1:z.re=h
  · let A:ℂ→ℂ:=fun w=>(h:ℂ)-w
    let B:ℂ→ℂ:=fun w=>(k:ℂ)-w
    have hA:Continuous A:=by unfold A;fun_prop
    have hB:Continuous B:=by unfold B;fun_prop
    have hAz:(A z).re=0:=by simp[A,h1]
    obtain ⟨w,hw,hL⟩:=actual_QC_strip_lower_limit hh hk hκ hκ1 (actual_QC_strip_reversed P) hAz
    have hT:Tendsto A (𝓝[verticalStrip h]z) (𝓝[verticalStrip h](A z)):=
      tendsto_nhdsWithin_iff.2 ⟨hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin fun x hx=>by change 0<h-x.re∧h-x.re<h;exact ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩⟩
    have hL':Tendsto (B∘B∘T∘A∘A) (𝓝[verticalStrip h]z) (𝓝 (B w)):=
      hB.continuousAt.tendsto.comp (hL.comp hT)
    have hFinal:Tendsto T (𝓝[verticalStrip h]z) (𝓝 (B w)):=
      hL'.congr (fun x=>by simp[A,B,Function.comp_def])
    exact ⟨B w,hFinal,fun he=>False.elim (h0 he),fun _=>by simp[B,hw]⟩
  · have hzS:z∈verticalStrip h:=⟨lt_of_le_of_ne hzB.1 (Ne.symm h0),lt_of_le_of_ne hzB.2 h1⟩
    exact ⟨T z,P.cont z hzS,fun h=>False.elim (h0 h),fun h=>False.elim (h1 h)⟩
end GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits

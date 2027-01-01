/-
Private general-degree Multibrot. An actual marked annular end
with its geometric full inner continuum has a genuine low analytic
Jordan separating circle. The compact inner continuum is strictly
inside it, the lower source strip in the inside, and the adjacent
upper source strip strictly outside. No global physical projection
injectivity or local connectivity of the filled inner continuum.
-/
module
public import GeneralMultibrot.CanonicalUniversalEndMarking
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
public import GeneralMultibrot.AnalyticStripReflectionBound

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.CanonicalWinding
noncomputable section
namespace GeneralMultibrot.ActualLowAnnularJordanCollar
set_option maxHeartbeats 1700000

/-- Nonzero true winding about a point forces that point into the
actual bounded Jordan component; proved by the outside connectedness
and the exact vanishing far from the contour. -/
theorem actual_inside_of_nonzero_winding {J:ℝ→ℂ}
    (hJ:ContinuousOn J (Icc (0:ℝ) 1))(hp:J 0=J 1)
    (hC:TauCeti.IsJordanCurve (J '' Icc (0:ℝ) 1)){p:ℂ}
    (hOff:p∉J '' Icc (0:ℝ) 1)(hw:wind J p≠0):
    p∈TauCeti.filledHull (J '' Icc (0:ℝ) 1)\(J '' Icc (0:ℝ) 1):=by
  refine ⟨?_,hOff⟩
  by_contra hn
  let C:=J '' Icc (0:ℝ) 1
  have hB:Bornology.IsBounded (TauCeti.filledHull C):=
    TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded
  obtain ⟨B,hB⟩:=hB.exists_norm_le
  let q:ℂ:=((|B|+1:ℝ):ℂ)
  have hq:‖q‖=|B|+1:=by
    rw [show q=((|B|+1:ℝ):ℂ) from rfl,norm_real,Real.norm_of_nonneg (by positivity)]
  have hqn:q∉TauCeti.filledHull C:=by
    intro he
    have ht:=hB q he
    rw [hq] at ht
    linarith [le_abs_self B]
  have hzero:wind J q=0:=wind_far hJ hp (fun t ht=>by
    have h:=hB (J t) (TauCeti.subset_filledHull (mem_image_of_mem J ht))
    rw [hq];linarith [le_abs_self B])
  have hrank:(1:Cardinal)<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex];exact Cardinal.one_lt_two
  have hconn:= (TauCeti.isConnected_compl_filledHull hrank hC.isCompact.isBounded).isPreconnected
  have he:=wind_const hJ hp hconn
    (fun a ha t ht he=>ha (he ▸ TauCeti.subset_filledHull (mem_image_of_mem J ht))) hn hqn
  exact hw (he.trans hzero)

structure JordanCollar (K:Set ℂ)(h:ℝ)(Q:ℂ→ℂ)(D:Set ℂ) : Prop where
  hpos:0<h
  jordan:TauCeti.IsJordanDomain D
  inner:K⊆D
  avoids:MapsTo Q (stripBand (-h) h) Kᶜ
  dif:DifferentiableOn ℂ Q (stripBand (-h) h)
  der:∀z∈stripBand (-h) h,deriv Q z≠0
  periodic:∀z∈stripBand (-h) h,Q (z+I)=Q z
  fibers:∀z∈stripBand (-h) h,∀w∈stripBand (-h) h,Q z=Q w→∃n:ℤ,w=z+(n:ℂ)*I
  left:MapsTo Q (stripBand (-h) 0) D
  axis:∀t:ℝ,Q ((t:ℂ)*I)∈frontier D
  right:MapsTo Q (verticalStrip h) (closure D)ᶜ

/-- Genuine analytic Jordan collar of an actual universal annular end.
The source vertical strip is obtained by a true affine rotation and
translation of the actual strip. -/
theorem actual_low_Jordan_collar {K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h):
    ∃ y a:ℝ,0<a∧a<y∧y+a<h∧∃ D:Set ℂ,
      JordanCollar K a (fun z=>P ((y:ℂ)*I+I*z)) D:=by
  obtain ⟨ε,hε,hInj⟩:=U.af.inj
  let H:=min ε h
  have hH:0<H:=lt_min hε U.af.h_pos
  let y:=H/2
  have hy:0<y:=half_pos hH
  have hyh:y<h:=(half_lt_self hH).trans_le (min_le_right _ _)
  have hyε:y<ε:=(half_lt_self hH).trans_le (min_le_left _ _)
  let a:=y/2
  have ha:0<a:=half_pos hy
  have hay:a<y:=half_lt_self hy
  have hyah:y+a<h:=by dsimp [y,a,H];linarith [min_le_right ε h]
  have hyaε:y+a<ε:=by dsimp [y,a,H];linarith [min_le_left ε h]
  let J:ℝ→ℂ:=fun t=>P ((t:ℂ)+(y:ℂ)*I)
  have hJm(t:ℝ):((t:ℂ)+(y:ℂ)*I)∈S h:=by simp [S,hy,hyh]
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=U.af.diff.continuousOn.comp (by fun_prop) fun t _=>hJm t
  have hJp:J 0=J 1:=by
    dsimp [J]
    have hz:((y:ℂ)*I)∈S h:=by simpa using hJm 0
    simpa [add_comm] using (U.af.period _ hz).symm
  have hJi:InjOn J (Ico (0:ℝ) 1):=by
    intro s hs t ht he
    obtain ⟨n,hn⟩:=hInj _ (hJm s) _ (hJm t) (by simpa using hyε) (by simpa using hyε) he
    have hr:=congrArg Complex.re hn
    simp at hr
    have hnm:(n:ℝ)<1:=by linarith [hs.1,ht.2]
    have hnp:(-1:ℝ)<n:=by linarith [hs.2,ht.1]
    have hn1:n<1:=by exact_mod_cast hnm
    have hn0:-1<n:=by exact_mod_cast hnp
    have hnz:n=0:=by omega
    simpa [hnz] using hr.symm
  let C:=J '' Icc (0:ℝ) 1
  have hC:TauCeti.IsJordanCurve C:=TauCeti.isJordanCurve_image_Icc zero_lt_one hJc hJp hJi
  let D:=TauCeti.filledHull C\C
  have hDo:IsOpen D:=by
    change IsOpen (TauCeti.filledHull C\C)
    rw [←hC.interior_filledHull];exact isOpen_interior
  have hDb:Bornology.IsBounded D:=(TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded).subset diff_subset
  have hDFr:frontier D=C:=hC.frontier_filledHull_sdiff
  have hD:TauCeti.IsJordanDomain D:=⟨hDo,hC.isConnected_filledHull_sdiff,hDb,hDFr.symm ▸ hC⟩
  have hDK:K⊆D:=by
    intro p hp
    obtain ⟨lam,hlam,hNorm⟩:=E.phi_norm
    have hwn:wind J p=(-1:ℂ):=U.physical_winding (fun w hw=>E.theta_maps (hY hw))
      (fun w hw=>E.right _ (hY hw)) E.phi_diff (fun w hw he=>E.phi_maps hw (he ▸ hp)) hlam hNorm y hy hyh
    have hOff:p∉C:=by
      rintro ⟨t,ht,rfl⟩
      exact hY (U.af.maps (hJm t)) hp
    exact actual_inside_of_nonzero_winding hJc hJp hC hOff (by rw [hwn];norm_num)
  let q:ℂ→ℂ:=fun z=>P ((y:ℂ)*I+I*z)
  let B:=stripBand (-a) a
  have hb(z:ℂ)(hz:z∈B):((y:ℂ)*I+I*z)∈S h:=by
    change 0<((y:ℂ)*I+I*z).im∧((y:ℂ)*I+I*z).im<h
    simp
    constructor <;> linarith [hz.1,hz.2,hay,hyah]
  have hbε(z:ℂ)(hz:z∈B):((y:ℂ)*I+I*z).im<ε:=by simp;linarith [hz.2,hyaε]
  have hqd:DifferentiableOn ℂ q B:=U.af.diff.comp (by fun_prop) hb
  have hqne:∀z∈B,deriv q z≠0:=by
    intro z hz
    have hd:=((U.af.diff.differentiableAt ((isOpen_S h).mem_nhds (hb z hz))).hasDerivAt.comp z
      (((hasDerivAt_id' z).const_mul I).const_add ((y:ℂ)*I)))
    change deriv (fun z=>P ((y:ℂ)*I+I*z)) z≠0
    rw [show deriv (fun z=>P ((y:ℂ)*I+I*z)) z=deriv P ((y:ℂ)*I+I*z)*I by
      simpa [Function.comp_def] using hd.deriv]
    exact mul_ne_zero (U.af.deriv_ne _ (hb z hz)) I_ne_zero
  have hqper:∀z∈B,q (z+I)=q z:=by
    intro z hz
    have he:((y:ℂ)*I+I*(z+I))=((y:ℂ)*I+I*z)+(-1:ℤ):=by push_cast;linear_combination I_sq
    change P ((y:ℂ)*I+I*(z+I))=P ((y:ℂ)*I+I*z)
    rw [he,U.af.per (hb z hz)]
  have hqfib:∀z∈B,∀w∈B,q z=q w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hInj _ (hb z hz) _ (hb w hw) (hbε z hz) (hbε w hw) he
    refine ⟨-n,mul_left_cancel₀ I_ne_zero ?_⟩
    push_cast at hn ⊢
    calc
      I*w=I*z+(n:ℂ):=by linear_combination hn
      _=I*(z+(-(n:ℂ))*I):=by linear_combination (n:ℂ)*I_sq
  have hAxis:∀t:ℝ,q ((t:ℂ)*I)∈C:=by
    intro t
    let n:ℤ:=⌊-t⌋
    let s:ℝ:=-t-(n:ℝ)
    have hs:s∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨s,hs,?_⟩
    change P ((s:ℂ)+(y:ℂ)*I)=P ((y:ℂ)*I+I*((t:ℂ)*I))
    have he:((y:ℂ)*I+I*((t:ℂ)*I))=((s:ℂ)+(y:ℂ)*I)+(n:ℂ):=by dsimp [s];push_cast;linear_combination (t:ℂ)*I_sq
    rw [he,U.af.per (hJm s)]
  have hCq:C⊆q '' {z:ℂ|z.re=0}:=by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(-t:ℂ)*I,by simp,?_⟩
    change P ((y:ℂ)*I+I*((-t:ℂ)*I))=P ((t:ℂ)+(y:ℂ)*I)
    congr 1
    push_cast;linear_combination -(t:ℂ)*I_sq
  -- Work first on the entire low original strip below the contour.
  let L:=S y
  have hLS:L⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hyh⟩
  have hLP: IsPreconnected (P '' L):=
    ((convex_Ioo 0 y).linear_preimage Complex.imCLM.toLinearMap).isPreconnected.image P (U.af.diff.continuousOn.mono hLS)
  have hLoff:P '' L⊆Cᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht,he⟩
    obtain ⟨n,hn⟩:=hInj _ (hLS hz) _ (hJm t) (hz.2.trans hyε) (by simpa using hyε) he.symm
    have hi:=congrArg Complex.im hn
    simp at hi
    linarith [hz.2]
  have hLmeets:(P '' L∩D).Nonempty:=by
    obtain ⟨δ,hδ,hδD⟩:=U.af.low D (hDo.mem_nhdsSet.mpr hDK)
    let z:ℂ:=((min δ y/2:ℝ):ℂ)*I
    have hsmall:0<min δ y:=lt_min hδ hy
    have hz:z∈L:=by simp [z,L,S,half_pos hsmall,(half_lt_self hsmall).trans_le (min_le_right _ _)]
    have hzδ:z.im<δ:=by simpa [z] using (half_lt_self hsmall).trans_le (min_le_left _ _)
    exact ⟨P z,mem_image_of_mem _ hz,hδD z (hLS hz) hzδ⟩
  obtain ⟨u,hu,huD⟩:=hLmeets
  have hLinside:P '' L⊆D:=by
    have hcomp:=hLP.subset_connectedComponentIn hu hLoff
    rwa [←hC.filledHull_sdiff_eq_connectedComponentIn huD] at hcomp
  have hqLeft:MapsTo q (stripBand (-a) 0) D:=by
    intro z hz
    have hzL:((y:ℂ)*I+I*z)∈L:=by
      change 0<((y:ℂ)*I+I*z).im∧((y:ℂ)*I+I*z).im<y
      simp;constructor <;> linarith [hz.1,hz.2,hay]
    exact hLinside (mem_image_of_mem _ hzL)
  let R:=verticalStrip a
  have hRsub:R⊆B:=fun z hz=>⟨(neg_lt_zero.mpr ha).trans hz.1,hz.2⟩
  have hRc:IsPreconnected (q '' R):=(stripBand_convex 0 a).isPreconnected.image _ (hqd.continuousOn.mono hRsub)
  have hRoff:q '' R⊆Cᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ hc
    obtain ⟨w,hw,he⟩:=hCq hc
    have hwB:w∈B:=by change w.re=0 at hw;change -a<w.re∧w.re<a;simp [hw,ha]
    obtain ⟨n,hn⟩:=hqfib _ hwB _ (hRsub hz) he
    have hr:=congrArg Complex.re hn
    have hw0:w.re=0:=hw
    simp [Complex.mul_re,hw0] at hr
    exact hz.1.ne' hr
  have hqRight:MapsTo q R (closure D)ᶜ:=by
    let z:ℂ:=((a/2:ℝ):ℂ)
    have hz:z∈R:=by simp [z,R,verticalStrip,half_pos ha,half_lt_self ha]
    have hpcomp:=hRc.subset_connectedComponentIn (mem_image_of_mem _ hz) hRoff
    rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl (hRoff (mem_image_of_mem _ hz)) with he|he
    · rw [he] at hpcomp
      exfalso
      have hBall: q '' B⊆closure D:=by
        rintro _ ⟨w,hw,rfl⟩
        rcases lt_trichotomy w.re 0 with hn|hn|hn
        · exact subset_closure (hqLeft ⟨hw.1,hn⟩)
        · have hw':w=(w.im:ℂ)*I:=Complex.ext (by simp [hn]) (by simp)
          rw [hw']
          apply frontier_subset_closure
          rw [hDFr];exact hAxis w.im
        · exact subset_closure (hpcomp (mem_image_of_mem _ ⟨hn,hw.2⟩))
      have h0:(0:ℂ)∈B:=by simp [B,stripBand,ha]
      have hN:q '' B∈𝓝 (q 0):=by
        have hA:AnalyticAt ℂ q 0:=hqd.analyticAt ((stripBand_open _ _).mem_nhds h0)
        have hrs:=hA.hasStrictDerivAt
        rw [←hrs.map_nhds_eq (hqne _ h0)]
        exact image_mem_map ((stripBand_open _ _).mem_nhds h0)
      have hIn:q 0∈interior (closure D):=mem_interior_iff_mem_nhds.mpr (mem_of_superset hN hBall)
      have hEq:interior (closure D)=D:=by
        change interior (closure (TauCeti.filledHull C\C))=TauCeti.filledHull C\C
        rw [hC.closure_filledHull_sdiff,hC.interior_filledHull]
      rw [hEq] at hIn
      have hq0:q 0∈C:=by simpa using hAxis 0
      exact hIn.2 hq0
    · rw [he,←hC.closure_filledHull_sdiff] at hpcomp
      exact fun w hw=>hpcomp (mem_image_of_mem _ hw)
  refine ⟨y,a,ha,hay,hyah,D,ha,hD,hDK,?_,hqd,hqne,hqper,hqfib,hqLeft,?_,hqRight⟩
  · exact fun z hz=>hY (U.af.maps (hb z hz))
  · intro t;rw [hDFr];exact hAxis t

end GeneralMultibrot.ActualLowAnnularJordanCollar

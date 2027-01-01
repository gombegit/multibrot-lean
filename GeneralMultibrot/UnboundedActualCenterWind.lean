/- Actual all-degree polynomial winding data at a superattracting
center. All physical marks, multiplicities and preimage covers are
deduced from the checked centered Fatou phase dynamics. -/
module
public import GeneralMultibrot.UnboundedNoWinding
public import GeneralMultibrot.CenterInternalFixedMarks
public import GeneralMultibrot.PullbackTailPersistence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.UnboundedNoWinding
open GeneralMultibrot.UnboundedPLYNetLoop (Sh Sh_norm)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.UnboundedCuspTheory (Univ isPathConnected_compl)
open GeneralMultibrot.BoundedUniversalCoverCore
namespace GeneralMultibrot.UnboundedActualCenterWind
set_option maxHeartbeats 2500000

/-- The entire actual finite center orbit, independent of the chosen
representatives of the phase indices. -/
def centerMarks (d:ℕ) (c:ℂ):Set ℂ:=range (fun i:ℕ=>orbitPoint d c 0 i)

lemma centerMarks_eq {d p:ℕ} {c:ℂ} (hc:IsCenter d c p):
    centerMarks d c=(fun i:ℕ=>orbitPoint d c 0 i) '' Iio p:=by
  ext z;constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i%p,Nat.mod_lt _ hc.periodic.1,(center_orbit_mod hc i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,rfl⟩
lemma centerMarks_finite {d p:ℕ} {c:ℂ} (hc:IsCenter d c p):(centerMarks d c).Finite:=by
  rw [centerMarks_eq hc];exact (finite_Iio p).image _

lemma preMarks_finite {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p) (n:ℕ):
    (((criticalIter d c)^[n])⁻¹' centerMarks d c).Finite:=by
  have e:((criticalIter d c)^[n])⁻¹' centerMarks d c=
      ⋃ w∈centerMarks d c,{z:ℂ|orbitPoint d c z n=w}:=by ext z;simp [orbitPoint]
  rw [e]
  exact (centerMarks_finite hc).biUnion fun w hw=>finite_actual_iterate_fiber hd c w n

/-- The actual arbitrary iterate is an unramified covering over the
complement of the full actual center orbit. Composing its restriction
with the genuine preimage disk cover gives a universal disk cover. -/
lemma actual_iterate_univ {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p) (n:ℕ)
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[n])⁻¹' centerMarks d c)ᶜ P):
    Univ (centerMarks d c)ᶜ (fun z=>(iteratedPolynomial d c n).eval (P z)):=by
  let f:ℂ→ℂ:=(criticalIter d c)^[n]
  let X:=(centerMarks d c)ᶜ
  let Y:=(f⁻¹' centerMarks d c)ᶜ
  have hX:IsOpen X:=(centerMarks_finite hc).isClosed.isOpen_compl
  have hY:IsOpen Y:=(preMarks_finite hd hc n).isClosed.isOpen_compl
  have hAvoid: X⊆(criticalValueSet d c n)ᶜ:=by
    intro z hz h
    obtain ⟨i,hi,he⟩:=h
    exact hz ⟨i,he⟩
  have hfm:MapsTo f Y X:=fun z hz=>hz
  have hcov:IsCoveringMap hfm.restrict:=((iterate_isCoveringMapOn hd c n).mono hAvoid).isCoveringMap_restrictPreimage
  have hfd:Differentiable ℂ f:=GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n
  have A:DCov Y f X:=DCov.of_cov hY hfd.differentiableOn hfm hcov
  have B:DCov (ball (0:ℂ) 1) P Y:=⟨hP.diff,hP.maps,hP.deriv_ne,hP.lift⟩
  have C:=A.comp hY isOpen_ball B
  have e:(fun z=>(iteratedPolynomial d c n).eval (P z))=f∘P:=funext fun z=>iteratedPolynomial_eval d c (P z) n
  rw [e]
  exact ⟨C.diff,C.maps,C.der,C.lift⟩

lemma iteratePolDiff_succ (d:ℕ) (c w:ℂ) (n:ℕ):
    iteratedPolynomial d c (n+1)-Polynomial.C (orbitPoint d c w (n+1))=
      (iteratedPolynomial d c n)^d-(Polynomial.C (orbitPoint d c w n))^d:=by
  rw [iteratedPolynomial,show orbitPoint d c w (n+1)=(orbitPoint d c w n)^d+c by
    simp only [orbitPoint,Function.iterate_succ_apply',criticalIter]]
  simp only [Polynomial.add_comp,Polynomial.pow_comp,Polynomial.X_comp,Polynomial.C_comp,Polynomial.C_add,Polynomial.C_pow]
  ring

lemma diff_dvd_follow (d:ℕ) (c w:ℂ) {m:ℕ} {A:ℂ[X]}
    (h:A∣iteratedPolynomial d c m-Polynomial.C (orbitPoint d c w m)) (j:ℕ):
    A∣iteratedPolynomial d c (m+j)-Polynomial.C (orbitPoint d c w (m+j)):=by
  induction j with
  | zero=>simpa using h
  | succ j ih=>
    rw [←Nat.add_assoc,iteratePolDiff_succ]
    exact ih.trans (sub_dvd_pow_sub_pow _ _ d)

lemma center_phase_period_return {d p:ℕ} {c:ℂ} (hc:IsCenter d c p) (i:ℕ):
    IsPeriodicPt (criticalIter d c) p (orbitPoint d c 0 i):=by
  change (criticalIter d c)^[p] ((criticalIter d c)^[i] 0)=(criticalIter d c)^[i] 0
  rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,show (criticalIter d c)^[p] 0=0 from hc.periodic.2]

/-- Every orbit phase meets the critical point in its next full period,
so each additional period raises any previously known divisor to its
actual dth power. -/
lemma actual_divisor_gain {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {i:ℕ} (hi:i<p) {h:ℕ} {A:ℂ[X]}
    (hA:A∣iteratedPolynomial d c (h*p)-Polynomial.C (orbitPoint d c (orbitPoint d c 0 i) (h*p))):
    A^d∣iteratedPolynomial d c ((h+1)*p)-Polynomial.C (orbitPoint d c (orbitPoint d c 0 i) ((h+1)*p)):=by
  let w:=orbitPoint d c 0 i
  let r:=if i=0 then 0 else p-i
  have hr:r<p:=by
    dsimp [r];split_ifs with h
    · exact hc.periodic.1
    · omega
  have hret:orbitPoint d c w (h*p)=w:=by
    change (criticalIter d c)^[h*p] w=w
    rw [Nat.mul_comm,Function.iterate_mul]
    exact Function.iterate_fixed (center_phase_period_return hc i) h
  have hzero:orbitPoint d c w (h*p+r)=0:=by
    change (criticalIter d c)^[h*p+r] w=0
    rw [Nat.add_comm,Function.iterate_add_apply]
    change (criticalIter d c)^[r] (orbitPoint d c w (h*p))=0
    rw [hret]
    change (criticalIter d c)^[r] ((criticalIter d c)^[i] 0)=0
    rw [←Function.iterate_add_apply]
    dsimp [r];split_ifs with hi0
    · simp [hi0]
    · rw [show p-i+i=p by omega]; exact hc.periodic.2
  have h1:=diff_dvd_follow d c w hA r
  have h1':A∣iteratedPolynomial d c (h*p+r):=by rw [hzero,Polynomial.C_0,sub_zero] at h1;exact h1
  have h2:A^d∣iteratedPolynomial d c ((h*p+r)+1)-Polynomial.C (orbitPoint d c w ((h*p+r)+1)):=by
    rw [iteratePolDiff_succ,hzero,Polynomial.C_0,zero_pow (by omega),sub_zero]
    exact pow_dvd_pow_of_dvd h1' d
  have h3:=diff_dvd_follow d c w h2 (p-(r+1))
  have e:(h*p+r)+1+(p-(r+1))=(h+1)*p:=by rw [Nat.add_mul];omega
  rwa [e] at h3

/-- Exact lower local multiplicity d^h at every actual orbit phase. -/
lemma center_iterate_multiplicity {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {i:ℕ} (hi:i<p) (h:ℕ):
    (X-Polynomial.C (orbitPoint d c 0 i))^(d^h)∣
      iteratedPolynomial d c (h*p)-Polynomial.C (orbitPoint d c 0 i):=by
  let w:=orbitPoint d c 0 i
  have key:∀ h:ℕ,(X-Polynomial.C w)^(d^h)∣
      iteratedPolynomial d c (h*p)-Polynomial.C (orbitPoint d c w (h*p)):=by
    intro h
    induction h with
    | zero=>simp [iteratedPolynomial,orbitPoint]
    | succ h ih=>
      have H:=actual_divisor_gain hd hc hi (h:=h) ih
      simpa only [←pow_mul,←pow_succ] using H
  have hw:orbitPoint d c w (h*p)=w:=by
    change (criticalIter d c)^[h*p] w=w
    rw [Nat.mul_comm,Function.iterate_mul]
    exact Function.iterate_fixed (center_phase_period_return hc i) h
  simpa only [hw] using key h

/-- The actual full-cycle marked coordinate excludes every other center
phase even on its closed disk. -/
lemma actual_phase_chart_avoids_other_marks {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:IsCenter d c p) (G:MarkedPhaseFamily d p c) {i j:ℕ}
    (hi:i<p) (hj:j<p) (hij:i≠j) :
    ∀ b∈closedBall (0:ℂ) 1,G.H i b≠orbitPoint d c 0 j:=by
  obtain ⟨C,hC⟩:=G.chart i hi.le
  intro b hb he
  have hI:(criticalIter d c)^[j] 0∈interior (filledJuliaSet d c):=(center_finite_interiority hd hc).2.1 j
  have hJ:orbitPoint d c 0 j∈phaseFatou d c j:=mem_connectedComponentIn hI
  have hCL:G.H i b∈closure (phaseFatou d c i):=by rw [hC];exact C.bijClosed.mapsTo hb
  rw [he] at hCL
  obtain ⟨y,hyJ,hyI⟩:=mem_closure_iff.mp hCL (phaseFatou d c j) (fatouComponent_isOpen _ _ _) hJ
  have hE:phaseFatou d c i=phaseFatou d c j:=by
    unfold phaseFatou fatouComponent at *
    exact (connectedComponentIn_eq hyI).trans (connectedComponentIn_eq hyJ).symm
  exact center_actual_phase_distinct hd hc hi hj hij hE

lemma actual_phase_chart_avoids_marks_except_center {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:IsCenter d c p) (G:MarkedPhaseFamily d p c) {i:ℕ} (hi:i<p):
    ∀ b∈closedBall (0:ℂ) 1,b≠0→G.H i b∉centerMarks d c:=by
  obtain ⟨C,hC⟩:=G.chart i hi.le
  intro b hb hb0 hw
  rw [centerMarks_eq hc] at hw
  obtain ⟨j,hj,he⟩:=hw
  by_cases hji:j=i
  · subst j
    apply hb0
    apply C.bijClosed.injOn hb (mem_closedBall_self zero_le_one)
    rw [C.base,←hC]
    exact he.symm
  · exact actual_phase_chart_avoids_other_marks hd hc G hi hj (Ne.symm hji) b hb he.symm

/-- Actual all-level power return in marked coordinates. -/
lemma actual_phase_power_return {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:IsCenter d c p) (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    (h:ℕ) {b:ℂ} (hb:‖b‖≤1):
    (criticalIter d c)^[h*p] (G.H j b)=G.H j (b^(d^h)):=by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [Nat.succ_mul,add_comm (h*p) p,Function.iterate_add_apply,ih]
    rw [actual_marked_phase_return hc.periodic.1 G j hj _ (mem_closedBall_zero_iff.mpr (by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hb))]
    rw [←pow_mul,←pow_succ]

/-- Genuine WindData (arbitrary d, h, and distinct phase marks):
all geometric and algebraic fields are supplied by actual center
dynamics. The only later analytic inputs are quantitative arm bounds. -/
theorem actual_center_wind_data {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {i j:ℕ} (hi:i<p) (hj:j<p) (hij:i≠j) (h:ℕ):
    WindData (centerMarks d c)ᶜ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ
      (iteratedPolynomial d c (h*p)) (G.H j) (d^h) (orbitPoint d c 0 i):=by
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hg:(∀ b:ℂ,‖b‖≤1→G.H j b≠orbitPoint d c 0 i):=
    fun b hb=>actual_phase_chart_avoids_other_marks hd hc G hj hi hij.symm b (mem_closedBall_zero_iff.mpr hb)
  have hq:∀ b:ℂ,‖b‖≤1→(iteratedPolynomial d c (h*p)).eval (G.H j b)=G.H j (b^(d^h)):=
    fun b hb=>(iteratedPolynomial_eval d c (G.H j b) (h*p)).trans (actual_phase_power_return hd hc G hj h hb)
  have hne:iteratedPolynomial d c (h*p)-Polynomial.C (orbitPoint d c 0 i)≠0:=by
    intro hz
    have e:=congrArg (Polynomial.eval (G.H j 0)) hz
    rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_zero,hq 0 (by simp),zero_pow (by positivity)] at e
    exact hg 0 (by simp) (sub_eq_zero.mp e)
  refine ⟨(preMarks_finite hd hc _).isClosed.isOpen_compl,(isPathConnected_compl (preMarks_finite hd hc _)).isConnected.isPreconnected,
    fun P hP=>actual_iterate_univ hd hc _ hP,by positivity,hC.symm ▸ C.cont,hC.symm ▸ C.bijClosed.injOn,hC.symm ▸ C.holo,hq,hg,?_,
    fun hmem=>hmem ⟨i,rfl⟩,hne,(Polynomial.le_rootMultiplicity_iff hne).mpr (center_iterate_multiplicity hd hc hi h)⟩
  intro b hb
  have hB:=Sh_norm (by positivity:0<d^h) hb
  intro hmem
  change (criticalIter d c)^[h*p] (G.H j b)∈centerMarks d c at hmem
  rw [actual_phase_power_return hd hc G hj h hB.1] at hmem
  exact actual_phase_chart_avoids_marks_except_center hd hc G hj _ (mem_closedBall_zero_iff.mpr (by
    rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hB.1)) (pow_ne_zero _ hB.2) hmem

end GeneralMultibrot.UnboundedActualCenterWind

/- Stability of a real invariant boundary radius at an actual repelling
point. First-exit trapping uses only interior local-uniform chart
continuity and a uniform repelling boundary estimate; not global
continuity of the Julia set. -/
module
public import GeneralMultibrot.ActualPositiveBasinMark
public import GeneralMultibrot.PeriodicParameterExclusion

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedReturnModel GeneralMultibrot.ActualPositiveBasinMark
namespace GeneralMultibrot.RadialMarkStability
set_option maxHeartbeats 1000000

/-- A first-exit argument along the real radius. -/
theorem radius_tail_trap {f:ℝ→ℂ} {F:ℂ→ℂ} {B:ℝ→ℝ}
    {z:ℂ} {R x₀ x₁:ℝ} (hR:0<R) (hx₀:-1<x₀) (hx₁:x₀≤x₁) (hx10:x₁<0)
    (hf:ContinuousOn f (Ioo (-1:ℝ) 0))
    (hF:∀ w∈sphere z R,R<dist (F w) z)
    (hhead:∀ x∈Icc x₀ x₁,dist (f x) z<R)
    (hConj:∀ x∈Ioo (-1:ℝ) 0,F (f x)=f (B x))
    (hB:∀ x∈Ioo (-1:ℝ) x₀,x<B x ∧ B x≤x₁) :
    ∀ x∈Ioo (-1:ℝ) x₀,dist (f x) z<R := by
  intro x hx
  by_contra! hbad
  let K := {s∈Icc x x₀|R≤dist (f s) z}
  have hsub : Icc x x₀⊆Ioo (-1:ℝ) 0 := fun s hs=>⟨hx.1.trans_le hs.1,hs.2.trans_lt (hx₁.trans_lt hx10)⟩
  have hC : ContinuousOn (fun s:ℝ=>dist (f s) z) (Icc x x₀) :=
    by simpa only [dist_eq_norm,Pi.sub_apply] using ((hf.mono hsub).sub continuousOn_const).norm
  have hKcl : IsClosed K := hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hKcl (fun _ h=>h.1)
  obtain ⟨s,hs,hmax⟩ := hK.exists_isGreatest ⟨x,⟨le_rfl,hx.2.le⟩,hbad⟩
  have hs₀ : s<x₀ := lt_of_le_of_ne hs.1.2 (fun he=>not_le_of_gt (hhead x₀ ⟨le_rfl,hx₁⟩) (he ▸ hs.2))
  have hsL : -1<s := hx.1.trans_le hs.1.1
  have hEq : dist (f s) z=R := by
    apply le_antisymm _ hs.2
    by_contra! hgt
    have hCont : ContinuousWithinAt (fun t:ℝ=>dist (f t) z) (Icc x x₀) s := hC s hs.1
    have hc' : ContinuousOn (fun t:ℝ=>dist (f t) z) (Icc s x₀) :=
      hC.mono (Icc_subset_Icc hs.1.1 le_rfl)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hs₀.le hc' 
      (show R∈Icc (dist (f x₀) z) (dist (f s) z) from ⟨(hhead x₀ ⟨le_rfl,hx₁⟩).le,hgt.le⟩)
    have hts : s<t := lt_of_le_of_ne ht.1 (fun h=>hgt.ne (h ▸ he).symm)
    exact (not_lt_of_ge (hmax ⟨⟨hs.1.1.trans ht.1,ht.2⟩,he.ge⟩)) hts
  have hBs := hB s ⟨hsL,hs₀⟩
  have hInside : dist (f (B s)) z<R := by
    rcases le_or_gt x₀ (B s) with h | h
    · exact hhead (B s) ⟨h,hBs.2⟩
    · by_contra! hbad'
      exact (not_lt_of_ge (hmax ⟨⟨hs.1.1.trans hBs.1.le,h.le⟩,hbad'⟩)) hBs.1
  have hSphere : f s∈sphere z R := mem_sphere.mpr hEq
  have hOut := hF (f s) hSphere
  rw [hConj s ⟨hsL,hs₀.trans (hx₁.trans_lt hx10)⟩] at hOut
  linarith

lemma mobius_antitone_interval {r:ℝ} (hr:0≤r) (hr':r<1) :
    AntitoneOn (mobius r) (Icc (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have hdx : 0<1-r*x := by
    have h:=mul_le_of_le_one_right hr hx.2
    linarith
  have hdy : 0<1-r*y := by
    have h:=mul_le_of_le_one_right hr hy.2
    linarith
  unfold mobius
  rw [div_le_div_iff₀ hdy hdx]
  have hS : 0≤1-r^2 := by nlinarith
  nlinarith [mul_nonneg hS (sub_nonneg.mpr hxy)]

lemma mobius_negative_range {r:ℝ} (hr:0≤r) (hr':r<1) {x:ℝ}
    (hx:x∈Icc (-1:ℝ) 0) : mobius r x∈Icc (0:ℝ) 1 := by
  have hden : 0<1-r*x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hx.2]
  unfold mobius
  refine ⟨div_nonneg (by linarith [hx.2]) hden.le,(div_le_one hden).2 ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (show 0≤1+x by linarith [hx.1])]

lemma returnMap_mono_negative {d:ℕ} (hd:0<d) {r:ℝ} (hr:0≤r) (hr':r<1) :
    MonotoneOn (returnMap d r) (Icc (-1:ℝ) 0) := by
  intro x hx y hy hxy
  have hx' := mobius_negative_range hr hr' hx
  have hy' := mobius_negative_range hr hr' hy
  have hm := mobius_antitone_interval hr hr' (show x∈Icc (-1:ℝ) 1 from ⟨hx.1,hx.2.trans zero_le_one⟩)
    (show y∈Icc (-1:ℝ) 1 from ⟨hy.1,hy.2.trans zero_le_one⟩) hxy
  have hpow := pow_le_pow_left₀ hy'.1 hm d
  have hA := mobius_antitone_interval (pow_nonneg hr d) (critical_power_lt_one hd hr hr')
  unfold returnMap
  exact hA ⟨(by linarith [pow_nonneg hy'.1 d]),pow_le_one₀ hy'.1 hy'.2⟩
    ⟨(by linarith [pow_nonneg hx'.1 d]),pow_le_one₀ hx'.1 hx'.2⟩ hpow

/-- Strict Schwarz estimate in the disk for an attracting
fixed point, using the already checked equality case. -/
theorem disk_strict_contract {B:ℂ→ℂ} (hBh:DifferentiableOn ℂ B (ball 0 1))
    (hBm:MapsTo B (ball 0 1) (ball 0 1)) (hB0:B 0=0)
    (hBd:‖deriv B 0‖<1) {w:ℂ} (hw:w∈ball (0:ℂ) 1) (hw0:w≠0) :
    ‖B w‖<‖w‖ := by
  have hm : MapsTo B (ball 0 1) (closedBall (B 0) 1) := by rw [hB0];exact hBm.mono_right ball_subset_closedBall
  have hle := Complex.norm_dslope_le_div_of_mapsTo_ball hBh hm hw
  have hs : ‖dslope B 0 w‖<1 := by
    rw [div_one] at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · have hEq : ‖dslope B 0 w‖=(1:ℝ)/1 := by simpa using h
      have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hBh hm hw hEq
      have hDer : HasDerivAt (fun z:ℂ=>B 0+(z-0) • dslope B 0 w) (dslope B 0 w) 0 := by
        simpa [smul_eq_mul] using ((hasDerivAt_id (0:ℂ)).mul_const (dslope B 0 w)).const_add (B 0)
      have hE : B=ᶠ[𝓝 (0:ℂ)] (fun z=>B 0+(z-0) • dslope B 0 w) :=
        isOpen_ball.eventually_mem (mem_ball_self one_pos) |>.mono he
      have he' := (hDer.congr_of_eventuallyEq hE).deriv
      rw [←he'] at h
      linarith
  rw [dslope_of_ne _ hw0,slope_def_field,hB0,sub_zero,sub_zero,norm_div] at hs
  exact (div_lt_one (norm_pos_iff.mpr hw0)).mp hs

/-- Any real invariant radius whose disk return is attracting
is strictly pushed toward the disk center. -/
theorem real_radius_moves_forward {d:ℕ} {r:ℝ} {B:ℂ→ℂ} {η:ℂ}
    (hη:‖η‖=1) (hBh:DifferentiableOn ℂ B (ball 0 1))
    (hBm:MapsTo B (ball 0 1) (ball 0 1)) (hB0:B 0=0) (hBd:‖deriv B 0‖<1)
    (hReal:∀ x∈Ioo (-1:ℝ) 0,B (η*(x:ℂ))=η*(returnMap d r x:ℂ)) :
    ∀ x∈Ioo (-1:ℝ) 0,x<returnMap d r x := by
  intro x hx
  have hw : η*(x:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonpos hx.2.le];linarith [hx.1]
  have hne : η*(x:ℂ)≠0 := mul_ne_zero (norm_pos_iff.mp (hη.symm ▸ one_pos)) (by exact_mod_cast hx.2.ne)
  have h := disk_strict_contract hBh hBm hB0 hBd hw hne
  rw [hReal x hx,norm_mul,norm_mul,hη,one_mul,one_mul,norm_real,norm_real,Real.norm_of_nonpos hx.2.le] at h
  have h' := abs_lt.mp h
  linarith

/-- Local stability identifies the actual moving radial landing with the
unique analytic repelling root branch. This only requires convergence of
the interior profiles on compact real subintervals. -/
theorem radial_landing_stable {ι:Type*} {l:Filter ι} [l.NeBot]
    {f:ι→ℝ→ℂ} {F:ι→ℂ→ℂ} {B:ι→ℝ→ℝ}
    {f₀:ℝ→ℂ} {B₀:ℝ→ℝ} {z₀:ℂ} {b z:ι→ℂ} {L R:ℝ}
    (hL:1<L) (hR:0<R)
    (hb:Tendsto b l (𝓝 z₀))
    (hf₀:Tendsto f₀ (𝓝[>] (-1:ℝ)) (𝓝 z₀))
    (hB₀:Tendsto B₀ (𝓝[>] (-1:ℝ)) (𝓝 (-1)))
    (hF:∀ᶠ i in l,∀ w∈closedBall (b i) R,L*dist w (b i)≤dist (F i w) (b i))
    (hProfiles:∀ x₀ x₁:ℝ,-1<x₀→x₀≤x₁→x₁<0→
      ∀ ε>0,∀ᶠ i in l,∀ x∈Icc x₀ x₁,dist (f i x) (f₀ x)<ε)
    (hModel:∀ x∈Ioo (-1:ℝ) 0,Tendsto (fun i=>B i x) l (𝓝 (B₀ x)))
    (hCont:∀ᶠ i in l,ContinuousOn (f i) (Ioo (-1:ℝ) 0))
    (hMono:∀ᶠ i in l,MonotoneOn (B i) (Icc (-1:ℝ) 0))
    (hAdvance:∀ᶠ i in l,∀ x∈Ioo (-1:ℝ) 0,x<B i x)
    (hConj:∀ᶠ i in l,∀ x∈Ioo (-1:ℝ) 0,F i (f i x)=f i (B i x))
    (hLand:∀ᶠ i in l,Tendsto (f i) (𝓝[>] (-1)) (𝓝 (z i)))
    (hzFix:∀ᶠ i in l,F i (z i)=z i) :
    ∀ᶠ i in l,z i=b i := by
  have hnear : ∀ᶠ x in 𝓝[>] (-1:ℝ),dist (f₀ x) z₀<R/3 :=
    Metric.tendsto_nhds.mp hf₀ (R/3) (by positivity)
  obtain ⟨ε,hε,hεnear⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let x₁:ℝ := -1+min ε 1/2
  have hx₁ : -1<x₁ := by dsimp [x₁];linarith [lt_min hε one_pos]
  have hx10 : x₁<0 := by dsimp [x₁];linarith [min_le_right ε (1:ℝ)]
  have h₁ (x:ℝ) (hx:-1<x) (hx':x≤x₁) : dist (f₀ x) z₀<R/3 := by
    apply hεnear
    refine ⟨?_,hx⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]
    have h := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left ε (1:ℝ))
    dsimp [x₁] at hx'
    linarith
  have hB₀ev : ∀ᶠ x in 𝓝[>] (-1:ℝ),B₀ x<x₁ := hB₀.eventually_lt_const hx₁
  obtain ⟨x₀,hx₀,hx₀',hB₀x⟩ : ∃ x₀:ℝ,-1<x₀ ∧ x₀<x₁ ∧ B₀ x₀<x₁ := by
    obtain ⟨x,hx,hx',hx''⟩ := ((show ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ), -1<x from self_mem_nhdsWithin).and
      ((show ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),x<x₁ from nhdsWithin_le_nhds (Iio_mem_nhds hx₁)).and hB₀ev)).exists
    exact ⟨x,hx,hx',hx''⟩
  have hx₀0 := hx₀'.trans hx10
  have hBev := (hModel x₀ ⟨hx₀,hx₀0⟩).eventually_lt_const hB₀x
  have hProfiles' := hProfiles x₀ x₁ hx₀ hx₀'.le hx10 (R/3) (by positivity)
  have hbnear := Metric.tendsto_nhds.mp hb (R/3) (by positivity)
  filter_upwards [hF,hProfiles',hbnear,hCont,hMono,hAdvance,hConj,hLand,hzFix,hBev] with i hiF hiProfiles hib hiCont hiMono hiAdvance hiConj hiLand hiFix hiB
  have hHead (x:ℝ) (hx:x∈Icc x₀ x₁) : dist (f i x) (b i)<R := by
    have h := dist_triangle4 (f i x) (f₀ x) z₀ (b i)
    rw [dist_comm z₀ (b i)] at h
    linarith [hiProfiles x hx,h₁ x (hx₀.trans_le hx.1) hx.2]
  have hB (x:ℝ) (hx:x∈Ioo (-1:ℝ) x₀) : x<B i x ∧ B i x≤x₁ := by
    refine ⟨hiAdvance x ⟨hx.1,hx.2.trans hx₀0⟩,?_⟩
    exact (hiMono (show x∈Icc (-1:ℝ) 0 from ⟨hx.1.le,(hx.2.trans hx₀0).le⟩)
      (show x₀∈Icc (-1:ℝ) 0 from ⟨hx₀.le,hx₀0.le⟩) hx.2.le).trans hiB.le
  have hSphere (w:ℂ) (hw:w∈sphere (b i) R) : R<dist (F i w) (b i) := by
    have hh := hiF w (sphere_subset_closedBall hw)
    rw [mem_sphere.mp hw] at hh
    nlinarith [mul_pos (sub_pos.mpr hL) hR]
  have hTail := radius_tail_trap hR hx₀ hx₀'.le hx10 hiCont hSphere hHead hiConj hB
  have hzBall : z i∈closedBall (b i) R := by
    apply isClosed_closedBall.mem_of_tendsto hiLand
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hx₀)] with x hx hx'
    exact mem_closedBall.mpr (hTail x ⟨hx,hx'⟩).le
  have he := hiF (z i) hzBall
  rw [hiFix] at he
  have hdist : dist (z i) (b i)=0 := by
    by_contra h
    nlinarith [mul_pos (sub_pos.mpr hL) (lt_of_le_of_ne dist_nonneg (Ne.symm h))]
  exact dist_eq_zero.mp hdist

end GeneralMultibrot.RadialMarkStability

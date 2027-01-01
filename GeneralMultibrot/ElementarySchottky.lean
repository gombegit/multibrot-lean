/-
Elementary Schottky estimate, independently formalized using Cauchy's
inequality, Bloch's weighted derivative argument and logarithmic lifts.
Reference for the elementary omitted-mesh construction: M. Stoll,
Introductory Complex Analysis, §16. No punctured-plane uniformization.
-/
module
public import GeneralMultibrot.ElementaryBlochOmission
public import GeneralMultibrot.ElementarySchottkyMesh
public import GeneralMultibrot.BoundedLocalBranches
public import GeneralMultibrot.TauCeti.Analysis.Convex.SimplyConnected

@[expose] public section
noncomputable section
open Set Metric Filter Topology Complex
namespace GeneralMultibrot.ElementarySchottky
open ElementaryBlochOmission ElementarySchottkyMesh
set_option maxHeartbeats 1300000

private theorem disk_log {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hn : ∀ z∈ball (0:ℂ) 1,f z≠0) :
    ∃ L : ℂ→ℂ,DifferentiableOn ℂ L (ball 0 1)∧L 0=log (f 0)∧
       ∀ z∈ball (0:ℂ) 1,exp (L z)=f z := by
  have hsc : IsSimplyConnected (ball (0:ℂ) 1) := Convex.isSimplyConnected (convex_ball (0:ℂ) 1) ⟨0,mem_ball_self one_pos⟩
  obtain ⟨L,hL,hEq⟩ := BoundedLocalBranches.holomorphic_log isOpen_ball hsc hf hn
  let P : ℂ→ℂ := fun z=>L z-L 0+log (f 0)
  refine ⟨P,(hL.sub_const _).add_const _,by simp [P],?_⟩
  intro z hz
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  change exp (L z-L 0+log (f 0))=f z
  rw [exp_add,exp_sub,hEq z hz,hEq _ h0,exp_log (hn _ h0),div_mul_cancel₀ _ (hn _ h0)]

private theorem disk_square_root {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hn : ∀ z∈ball (0:ℂ) 1,f z≠0) :
    ∃ u : ℂ→ℂ,DifferentiableOn ℂ u (ball 0 1)∧∀ z∈ball (0:ℂ) 1,(u z)^2=f z := by
  obtain ⟨L,hL,_,hEq⟩ := disk_log hf hn
  refine ⟨fun z=>exp (L z/2),(hL.div_const _).cexp,?_⟩
  intro z hz
  rw [pow_two,← exp_add,show L z/2+L z/2=L z from by ring,hEq z hz]

private theorem log_center_bound {w : ℂ} {R : ℝ} (hR : 1≤R)
    (hlo : 1/R≤‖w‖) (hhi : ‖w‖≤R) : ‖log w‖≤Real.log R+Real.pi := by
  have hRp : 0<R := by linarith
  have hw : 0<‖w‖ := (one_div_pos.2 hRp).trans_le hlo
  have h1 := Real.log_le_log (one_div_pos.2 hRp) hlo
  have h2 := Real.log_le_log hw hhi
  rw [one_div,Real.log_inv] at h1
  have hAbs : |Real.log ‖w‖|≤Real.log R := abs_le.2 ⟨h1,h2⟩
  calc ‖log w‖≤|(log w).re|+|(log w).im| := norm_le_abs_re_add_abs_im _
    _≤Real.log R+Real.pi := by rw [log_re,log_im];exact add_le_add hAbs (abs_arg_le_pi _)

private theorem mesh_norm_bound (z : ℂ) : ‖meshFunction z‖≤Real.exp (2*‖z‖) := by
  have h1 : ‖exp z‖≤Real.exp ‖z‖ := by rw [norm_exp];exact Real.exp_le_exp.2 (re_le_norm _)
  have h2 : ‖exp (-z)‖≤Real.exp ‖z‖ := by
    rw [norm_exp,← norm_neg z];exact Real.exp_le_exp.2 (re_le_norm _)
  have h3 : ‖exp z+exp (-z)‖≤2*Real.exp ‖z‖ := by
    have hh := norm_add_le (exp z) (exp (-z));linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg (exp z+exp (-z))) h3 2
  rw [meshFunction,norm_div,norm_pow,show ‖(4:ℂ)‖=(4:ℝ) from by norm_num]
  rw [two_mul,Real.exp_add]
  linarith [h4]

/-- Fixed compact positive lower and upper bound for the central value
implies a uniform Schottky bound throughout the closed half disk. -/
theorem bound_with_center_annulus {R : ℝ} (hR : 2≤R) :
    ∃ S : ℝ,0<S∧∀ f : ℂ→ℂ,DifferentiableOn ℂ f (ball 0 1)→
      (∀ z∈ball (0:ℂ) 1,f z≠0∧f z≠1)→1/R≤‖f 0‖→‖f 0‖≤R→
      ∀ z,‖z‖≤1/2→‖f z‖≤S := by
  let A := (Real.log R+Real.pi)/(2*Real.pi)
  have hR1 : 1≤R := by linarith
  have hA : 0≤A := by
    dsimp [A];exact div_nonneg (add_nonneg (Real.log_nonneg hR1) Real.pi_pos.le) Real.two_pi_pos.le
  let P := 2*(A+2)
  have hP : 1≤P := by dsimp [P];linarith
  have hP0 : 0<P := by linarith
  let B := Real.log P+Real.pi+2048
  let S := Real.exp (2*Real.pi*Real.exp (2*B))
  refine ⟨S,Real.exp_pos _,?_⟩
  intro f hf hO hLo hHi z hz
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hPiC : (2:ℂ)*↑Real.pi*I≠0 := by
    have hπ : (↑Real.pi:ℂ)≠0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero
  obtain ⟨L,hL,hL0,hLE⟩ := disk_log hf (fun w hw=>(hO w hw).1)
  let H : ℂ→ℂ := fun w=>L w/(2*↑Real.pi*I)
  have hHd : DifferentiableOn ℂ H (ball 0 1) := hL.div_const _
  have hHx (w : ℂ) (hw : w∈ball (0:ℂ) 1) : exp ((2*↑Real.pi*I)*H w)=f w := by
    rw [show (2*↑Real.pi*I)*H w=L w from by dsimp [H];field_simp, hLE w hw]
  have hNo (w : ℂ) (hw : w∈ball (0:ℂ) 1) (k : ℤ) : H w≠k := by
    intro he
    apply (hO w hw).2
    rw [← hHx w hw,he]
    apply exp_eq_one_iff.2
    refine ⟨k,?_⟩;ring
  have hH0 : ‖H 0‖≤A := by
    have h := log_center_bound hR1 hLo hHi
    rw [← hL0] at h
    have hnorm : ‖(2:ℂ)*↑Real.pi*I‖=2*Real.pi := by
      rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    dsimp [H,A];rw [norm_div,hnorm];gcongr
  obtain ⟨u,hu,hu2⟩ := disk_square_root hHd (fun w hw=>by simpa using hNo w hw 0)
  obtain ⟨v,hv,hv2⟩ := disk_square_root (hHd.sub_const 1) (fun w hw=>by
    change H w-1≠0
    exact sub_ne_zero.2 (by simpa using hNo w hw 1))
  have huv (w : ℂ) (hw : w∈ball (0:ℂ) 1) : (u w-v w)*(u w+v w)=1 := by
    have hvv := hv2 w hw
    change v w ^ 2=H w-1 at hvv
    linear_combination hu2 w hw-hvv
  have hdiff : DifferentiableOn ℂ (fun w=>u w-v w) (ball 0 1) := hu.fun_sub hv
  have hne (w : ℂ) (hw : w∈ball (0:ℂ) 1) : u w-v w≠0 := by
    intro he;have h := huv w hw;rw [he,zero_mul] at h;exact zero_ne_one h
  obtain ⟨G,hG,hG0,hGE⟩ := disk_log hdiff hne
  have hInv (w : ℂ) (hw : w∈ball (0:ℂ) 1) : exp (-G w)=u w+v w := by
    rw [exp_neg,hGE w hw]
    exact inv_eq_of_mul_eq_one_left (by rw [mul_comm];exact huv w hw)
  have hMesh (w : ℂ) (hw : w∈ball (0:ℂ) 1) : meshFunction (G w)=H w := by
    rw [meshFunction,hInv w hw,hGE w hw]
    linear_combination hu2 w hw
  have hOm : ∀ p : ℂ,∃ w∈ball p 16,w∉G '' ball 0 1 := by
    intro p
    obtain ⟨w,hw,m,hm⟩ := exists_integral_mesh_near p
    refine ⟨w,hw,?_⟩
    rintro ⟨t,ht,rfl⟩
    rw [hMesh t ht] at hm
    exact hNo t ht (m:ℤ) (by simpa using hm)
  have hu0 : ‖u 0‖≤A+2 := by
    have h := congrArg norm (hu2 _ h0)
    rw [norm_pow] at h
    nlinarith [norm_nonneg (u 0),sq_nonneg (‖u 0‖-1)]
  have hv0 : ‖v 0‖≤A+2 := by
    have h := congrArg norm (hv2 _ h0)
    change ‖v 0^2‖=‖H 0-1‖ at h
    rw [norm_pow] at h
    have hh := norm_sub_le (H 0) 1
    rw [norm_one] at hh
    nlinarith [norm_nonneg (v 0),sq_nonneg (‖v 0‖-1)]
  have hDiffHi : ‖u 0-v 0‖≤P := by dsimp [P];linarith [norm_sub_le (u 0) (v 0)]
  have hSumHi : ‖u 0+v 0‖≤P := by dsimp [P];linarith [norm_add_le (u 0) (v 0)]
  have hDiffLo : 1/P≤‖u 0-v 0‖ := by
    apply (div_le_iff₀ hP0).2
    have h := congrArg norm (huv 0 h0)
    rw [norm_mul,norm_one] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_left hSumHi (norm_nonneg _)
  have hGb : ‖G 0‖≤Real.log P+Real.pi := by
    rw [hG0]
    exact log_center_bound hP hDiffLo hDiffHi
  have hGz : ‖G z‖≤B := by
    have h := oscillation_bound hG hOm z hz
    have h' := norm_add_le (G z-G 0) (G 0)
    rw [sub_add_cancel] at h'
    dsimp [B];linarith
  have hz1 : z∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))
  have hHz : ‖H z‖≤Real.exp (2*B) := by
    rw [← hMesh z hz1]
    exact (mesh_norm_bound _).trans (Real.exp_le_exp.2 (by linarith))
  rw [← hHx z hz1,norm_exp]
  apply Real.exp_le_exp.2
  calc ((2*↑Real.pi*I)*H z).re≤‖(2*↑Real.pi*I)*H z‖ := re_le_norm _
    _=2*Real.pi*‖H z‖ := by rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg Real.pi_pos.le];norm_num
    _≤2*Real.pi*Real.exp (2*B) := mul_le_mul_of_nonneg_left hHz (by positivity)

/-- Schottky's omitted-pair disk estimate; no lower bound on the
central value is assumed. -/
theorem schottky_disk_bound :
    ∀ K : ℝ,∃ S : ℝ,∀ f : ℂ→ℂ,DifferentiableOn ℂ f (ball 0 1)→
      (∀ w∈ball (0:ℂ) 1,f w≠0∧f w≠1)→‖f 0‖≤K→
      ∀ w : ℂ,‖w‖≤1/2→‖f w‖≤S := by
  intro K
  let R := max K 2
  have hR : 2≤R := le_max_right _ _
  have hRp : 0<R := by linarith
  have hRi : 1/R≤(1/2:ℝ) := by
    apply (div_le_iff₀ hRp).2
    linarith
  obtain ⟨S,hS,hSb⟩ := bound_with_center_annulus hR
  refine ⟨S+1,?_⟩
  intro f hf hO hF w hw
  by_cases h : (1/2:ℝ)≤‖f 0‖
  · have hh := hSb f hf hO (hRi.trans h) (hF.trans (le_max_left _ _)) w hw
    linarith
  · let g : ℂ→ℂ := fun w=>1-f w
    have hg : DifferentiableOn ℂ g (ball 0 1) := hf.const_sub 1
    have hOg (z : ℂ) (hz : z∈ball (0:ℂ) 1) : g z≠0∧g z≠1 := by
      constructor
      · exact sub_ne_zero.2 (hO z hz).2.symm
      · intro he;apply (hO z hz).1;dsimp [g] at he;linear_combination -he
    have hGl : (1/2:ℝ)≤‖g 0‖ := by
      have h' := norm_add_le (g 0) (f 0)
      rw [show g 0+f 0=1 from by dsimp [g];ring,norm_one] at h'
      linarith
    have hGh : ‖g 0‖≤R := by
      have h' := norm_sub_le (1:ℂ) (f 0)
      rw [norm_one] at h'
      change ‖g 0‖≤_ at h'
      linarith
    have hGb := hSb g hg hOg (hRi.trans hGl) hGh w hw
    have h' := norm_sub_le (1:ℂ) (g w)
    rw [norm_one,show 1-g w=f w from by dsimp [g];ring] at h'
    linarith
end GeneralMultibrot.ElementarySchottky

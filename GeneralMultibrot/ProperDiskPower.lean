/-
Exact proper disk map normal form for a holomorphic unit-disk map with
one zero. No Blaschke-product classification is assumed. Factor the
actual zero, use properness to control the outer radii, and apply the
maximum modulus principle to the nonvanishing ratio and its inverse.
-/
module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import GeneralMultibrot.PowerCovering
@[expose] public section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ProperDiskPower
set_option maxHeartbeats 1200000

/-- Compactness of the preimage of a smaller closed disk gives a true
uniform escape to its complement near the unit circle. -/
theorem proper_disk_outer_bound {g : ℂ→ℂ} (t : ℝ) (ht : 0<t) (ht1 : t<1)
    (hg0 : g 0=0)
    (hProper : IsCompact (ball (0:ℂ) 1 ∩ g ⁻¹' closedBall 0 t)) :
    ∃ r∈Ioo 0 1,∀ z∈ball (0:ℂ) 1,r<‖z‖→t<‖g z‖ := by
  let C : Set ℂ := ball 0 1 ∩ g ⁻¹' closedBall 0 t
  have h0C : (0:ℂ)∈C := ⟨mem_ball_self one_pos,by
    change g 0∈closedBall (0:ℂ) t
    rw [hg0]; exact mem_closedBall_self ht.le⟩
  obtain ⟨x,hx,hmax⟩ := hProper.exists_isMaxOn ⟨0,h0C⟩ continuous_norm.continuousOn
  have hx1 : ‖x‖<1 := mem_ball_zero_iff.mp hx.1
  let r := (‖x‖+1)/2
  have hr : r∈Ioo 0 1 := ⟨by dsimp [r]; linarith [norm_nonneg x],by dsimp [r];linarith⟩
  refine ⟨r,hr,?_⟩
  intro z hz hzr
  by_contra! hn
  have hzC : z∈C := ⟨hz,mem_closedBall_zero_iff.mpr hn⟩
  have hle : ‖z‖≤‖x‖ := hmax hzC
  dsimp [r] at hzr
  linarith

/-- The exact holomorphic proper single-zero disk normal form. -/
theorem proper_disk_single_zero_power {g : ℂ→ℂ}
    (hgd : DifferentiableOn ℂ g (ball (0:ℂ) 1))
    (hmap : MapsTo g (ball (0:ℂ) 1) (ball (0:ℂ) 1))
    (hg0 : g 0=0)
    (hUnique : ∀ z∈ball (0:ℂ) 1,g z=0→z=0)
    (hProper : ∀ t∈Ioo (0:ℝ) 1,IsCompact (ball (0:ℂ) 1 ∩ g ⁻¹' closedBall 0 t)) :
    ∃ k : ℕ,0<k ∧ ∃ ω : ℂ,‖ω‖=1 ∧ EqOn g (fun z=>ω*z^k) (ball (0:ℂ) 1) := by
  let D := ball (0:ℂ) 1
  have h0D : (0:ℂ)∈D := mem_ball_self one_pos
  have hgA : AnalyticAt ℂ g 0 := hgd.analyticAt (isOpen_ball.mem_nhds h0D)
  have hne : ¬ ∀ᶠ z in 𝓝 (0:ℂ),g z=0 := by
    intro he
    have hD : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∈D :=
      (show ∀ᶠ z in 𝓝 (0:ℂ),z∈D from isOpen_ball.mem_nhds h0D).filter_mono nhdsWithin_le_nhds
    have hN : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∉({0}:Set ℂ) := self_mem_nhdsWithin
    obtain ⟨z,⟨hz,hzne⟩,hzg⟩ := ((hD.and hN).and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hzne (hUnique z hz hzg)
  obtain ⟨k,p,hp,hp0,he⟩ := hgA.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hk : 0<k := by
    by_contra! h
    have hzero := he.self_of_nhds
    have hkk : k=0 := by omega
    simp [hkk,hg0] at hzero
    exact hp0 hzero.symm
  let R := fun z : ℂ=>if z=0 then p 0 else g z/z^k
  have hR0 : R 0=p 0 := by simp [R]
  have hRp : R=ᶠ[𝓝 (0:ℂ)] p := by
    filter_upwards [he] with z hz
    by_cases hz0 : z=0
    · subst z; exact hR0
    · change (if z=0 then p 0 else g z/z^k)=p z
      rw [if_neg hz0,div_eq_iff (pow_ne_zero k hz0)]
      simpa [smul_eq_mul,sub_zero,mul_comm] using hz
  have hRa (z : ℂ) (hz : z∈D) : AnalyticAt ℂ R z := by
    by_cases hz0 : z=0
    · subst z
      exact hp.congr hRp.symm
    · have hag := hgd.analyticAt (isOpen_ball.mem_nhds hz)
      have hf : AnalyticAt ℂ (fun w=>g w/w^k) z := hag.div (analyticAt_id.pow _) (pow_ne_zero k hz0)
      apply hf.congr
      filter_upwards [continuousAt_id.eventually_ne hz0] with w hw
      change w≠0 at hw
      change g w/w^k=(if w=0 then p 0 else g w/w^k)
      rw [if_neg hw]
  have hRd : DifferentiableOn ℂ R D := fun z hz=>(hRa z hz).differentiableAt.differentiableWithinAt
  have hRne : ∀ z∈D,R z≠0 := by
    intro z hz
    by_cases hz0 : z=0
    · subst z; rwa [hR0]
    · change (if z=0 then p 0 else g z/z^k)≠0
      rw [if_neg hz0]
      exact div_ne_zero (fun h=>hz0 (hUnique z hz h)) (pow_ne_zero k hz0)
  have hFac : ∀ z∈D,g z=R z*z^k := by
    intro z hz
    by_cases hz0 : z=0
    · subst z; rw [hg0,zero_pow hk.ne',mul_zero]
    · change g z=(if z=0 then p 0 else g z/z^k)*z^k
      rw [if_neg hz0,div_mul_cancel₀ _ (pow_ne_zero k hz0)]
  have hRle : ∀ z∈D,‖R z‖≤1 := by
    intro z hz
    by_contra! hn
    have hz1 : ‖z‖<1 := mem_ball_zero_iff.mp hz
    have hcont : Continuous (fun r : ℝ=>r^k*‖R z‖) := by fun_prop
    have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),1<r^k*‖R z‖ :=
      (hcont.continuousAt.eventually (Ioi_mem_nhds (show 1 < (1:ℝ)^k*‖R z‖ by simpa using hn))).filter_mono nhdsWithin_le_nhds
    have hrad : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),r∈Ioo ‖z‖ 1 := Ioo_mem_nhdsLT hz1
    obtain ⟨r,hr,hr2⟩ := (hrad.and hnear).exists
    have hr0 : 0<r := (norm_nonneg z).trans_lt hr.1
    have hCl : closure (ball (0:ℂ) r)⊆D := by
      rw [closure_ball _ hr0.ne']; exact closedBall_subset_ball hr.2
    have hDiff : DiffContOnCl ℂ R (ball (0:ℂ) r) := (hRd.mono hCl).diffContOnCl
    have hBorder : ∀ w∈frontier (ball (0:ℂ) r),‖R w‖≤1/r^k := by
      intro w hw
      have hwD := hCl hw.1
      rw [frontier_ball _ hr0.ne',mem_sphere_zero_iff_norm] at hw
      have hgNorm : ‖g w‖<1 := mem_ball_zero_iff.mp (hmap hwD)
      rw [hFac w hwD,norm_mul,norm_pow,hw] at hgNorm
      exact (le_div_iff₀ (pow_pos hr0 _)).mpr hgNorm.le
    have hRz := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDiff
      hBorder (subset_closure (mem_ball_zero_iff.mpr hr.1))
    exact (not_le_of_gt hr2) (by
      have h := (le_div_iff₀ (pow_pos hr0 k)).mp hRz
      rwa [mul_comm] at h)
  let I := fun z : ℂ=>(R z)⁻¹
  have hId : DifferentiableOn ℂ I D := hRd.inv hRne
  have hIle : ∀ z∈D,‖I z‖≤1 := by
    intro z hz
    by_contra! hn
    have hzR : 0<‖R z‖ := norm_pos_iff.mpr (hRne z hz)
    have hRlt : ‖R z‖<1 := by
      change 1<‖(R z)⁻¹‖ at hn
      rw [norm_inv,← one_div,lt_div_iff₀ hzR,one_mul] at hn
      exact hn
    let t := (‖R z‖+1)/2
    have ht : t∈Ioo 0 1 := ⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
    have hRt : ‖R z‖<t := by dsimp [t];linarith
    obtain ⟨r₀,hr₀,hout⟩ := proper_disk_outer_bound t ht.1 ht.2 hg0 (hProper t ht)
    let r := (max r₀ ‖z‖+1)/2
    have hmax : max r₀ ‖z‖<1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
    have hr1 : r<1 := by dsimp [r]; linarith
    have hrM : max r₀ ‖z‖<r := by dsimp [r];linarith
    have hrz : ‖z‖<r := (le_max_right _ _).trans_lt hrM
    have hrr : r₀<r := (le_max_left _ _).trans_lt hrM
    have hr0 : 0<r := hr₀.1.trans hrr
    have hCl : closure (ball (0:ℂ) r)⊆D := by
      rw [closure_ball _ hr0.ne']; exact closedBall_subset_ball hr1
    have hDiff : DiffContOnCl ℂ I (ball (0:ℂ) r) := (hId.mono hCl).diffContOnCl
    have hBorder : ∀ w∈frontier (ball (0:ℂ) r),‖I w‖≤1/t := by
      intro w hw
      have hwD := hCl hw.1
      rw [frontier_ball _ hr0.ne',mem_sphere_zero_iff_norm] at hw
      have hG := hout w hwD (hw.symm ▸ hrr)
      have hR : t<‖R w‖ := by
        rw [hFac w hwD,norm_mul,norm_pow,hw] at hG
        exact hG.trans_le (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le))
      change ‖(R w)⁻¹‖≤1/t
      rw [norm_inv,← one_div]
      exact one_div_le_one_div_of_le ht.1 hR.le
    have hIz := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDiff
      hBorder (subset_closure (mem_ball_zero_iff.mpr hrz))
    change ‖(R z)⁻¹‖≤1/t at hIz
    rw [norm_inv,← one_div] at hIz
    exact (not_le_of_gt (one_div_lt_one_div_of_lt hzR hRt)) hIz
  have hRnorm : ∀ z∈D,‖R z‖=1 := by
    intro z hz
    have hle := hIle z hz
    change ‖(R z)⁻¹‖≤1 at hle
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (hRne z hz)),one_mul] at hle
    exact le_antisymm (hRle z hz) hle
  have hMax : IsMaxOn (norm ∘ R) D 0 := fun z hz=>by
    change ‖R z‖≤‖R 0‖
    rw [hRnorm z hz,hRnorm 0 h0D]
  have hConst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hRd h0D hMax
  refine ⟨k,hk,R 0,hRnorm 0 h0D,?_⟩
  intro z hz
  rw [hFac z hz,hConst hz]
  rfl

end GeneralMultibrot.ProperDiskPower

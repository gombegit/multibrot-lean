/-
Glue the exact closed annulus interpolation to the actual disk map and
the identity exterior. The resulting map of the plane is a true global
homeomorphism, with no ambient extension postulate.
-/
module
public import GeneralMultibrot.ActualAnnularInterpolationMap
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualClosedAnnularQuotient
noncomputable section
namespace GeneralMultibrot.ActualAmbientInterpolation
set_option maxHeartbeats 1000000

/-- Actual topological gluing of a prescribed analytic inner embedding
and exact marked round annulus interpolation, identity outside. -/
theorem actual_ambient_interpolation {m G:ℂ→ℂ} {r ρ c b:ℝ}
    (hr:1<r) (hc:0<c) (hcρ:c<ρ) (hb:0<b)
    (hscale:c*Real.exp (2*Real.pi*b)=ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ))
    (hGc:ContinuousOn G (closedAnnulus b))
    (hGb:BijOn G (roundAnnulus b) (ball (0:ℂ) ρ\m '' closedBall 0 1))
    (hGL:∀w:ℂ,‖w‖=1→G w=m w)
    (hGU:∀w:ℂ,‖w‖=Real.exp (2*Real.pi*b)→G w=((ρ/Real.exp (2*Real.pi*b):ℝ):ℂ)*w) :
    ∃ Ω:ℂ→ℂ,IsHomeomorph Ω ∧
      (∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ))) ∧
      (∀z:ℂ,c<‖z‖→‖z‖<ρ→Ω z=G (z/(c:ℂ))) ∧
      (∀z:ℂ,ρ≤‖z‖→Ω z=z) := by
  classical
  let S := closedBall (0:ℂ) c
  let T := closedBall (0:ℂ) ρ
  let K := m '' closedBall (0:ℂ) 1
  let X := ball (0:ℂ) ρ\K
  let L : ℂ→ℂ := fun z=>m (z/(c:ℂ))
  let M : ℂ→ℂ := fun z=>G (z/(c:ℂ))
  let N := S.piecewise L M
  let Ω := T.piecewise N id
  have hc0 : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have hρ : 0<ρ := hc.trans hcρ
  have hratio : ρ/c=Real.exp (2*Real.pi*b) := (div_eq_iff hc.ne').mpr (by nlinarith [hscale])
  have hnorm : ∀z:ℂ,‖z/(c:ℂ)‖=‖z‖/c := by intro z; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le]
  have hLmap : MapsTo (fun z:ℂ=>z/(c:ℂ)) S (ball (0:ℂ) r) := by
    intro z hz
    rw [mem_ball_zero_iff,hnorm]
    have h1 := (div_le_one hc).mpr (mem_closedBall_zero_iff.mp hz)
    exact h1.trans_lt hr
  have hLc : ContinuousOn L S := hm.continuousOn.comp (by fun_prop) hLmap
  have hMmap : MapsTo (fun z:ℂ=>z/(c:ℂ)) (T∩closure Sᶜ) (closedAnnulus b) := by
    intro z hz
    have hz1 : c≤‖z‖ := by
      have hc' := hz.2
      change z∈closure (closedBall (0:ℂ) c)ᶜ at hc'
      rw [closure_compl,interior_closedBall _ hc.ne'] at hc'
      exact not_lt.mp (by simpa [mem_ball_zero_iff] using hc')
    have hz2 : ‖z‖≤ρ := mem_closedBall_zero_iff.mp hz.1
    change 1≤‖z/(c:ℂ)‖ ∧ ‖z/(c:ℂ)‖≤Real.exp (2*Real.pi*b)
    rw [hnorm,←hratio]
    exact ⟨(one_le_div hc).mpr hz1,div_le_div_of_nonneg_right hz2 hc.le⟩
  have hMc : ContinuousOn M (T∩closure Sᶜ) := hGc.comp (by fun_prop) hMmap
  have hNcont : ContinuousOn N T := by
    apply ContinuousOn.piecewise _ ?_ hMc
    · intro z hz
      have hzS : ‖z‖=c := by
        have hx := hz.2
        change z∈frontier (closedBall (0:ℂ) c) at hx
        rw [frontier_closedBall _ hc.ne'] at hx
        exact mem_sphere_zero_iff_norm.mp hx
      have hn1 : ‖z/(c:ℂ)‖=1 := by rw [hnorm,hzS,div_self hc.ne']
      exact (hGL _ hn1).symm
    · exact hLc.mono (by rw [isClosed_closedBall.closure_eq]; exact inter_subset_right)
  have hNouter : ∀z:ℂ,‖z‖=ρ→N z=z := by
    intro z hz
    have hs : z∉S := by
      intro hzS
      have hx := mem_closedBall_zero_iff.mp hzS
      linarith
    rw [show N z=M z from piecewise_eq_of_notMem S L M hs]
    change G (z/(c:ℂ))=z
    have hn : ‖z/(c:ℂ)‖=Real.exp (2*Real.pi*b) := by rw [hnorm,hz,hratio]
    rw [hGU _ hn]
    have he : (ρ/Real.exp (2*Real.pi*b):ℝ)=c := (div_eq_iff (Real.exp_pos _).ne').mpr hscale.symm
    rw [he]
    field_simp
  have hΩc : Continuous Ω := by
    apply continuous_piecewise
    · intro z hz
      change z∈frontier (closedBall (0:ℂ) ρ) at hz
      rw [frontier_closedBall _ hρ.ne'] at hz
      exact hNouter z (mem_sphere_zero_iff_norm.mp hz)
    · rwa [isClosed_closedBall.closure_eq]
    · exact continuous_id.continuousOn
  have hΩL : ∀z:ℂ,‖z‖≤c→Ω z=L z := by
    intro z hz
    have hzS : z∈S := mem_closedBall_zero_iff.mpr hz
    have hzT : z∈T := mem_closedBall_zero_iff.mpr (hz.trans hcρ.le)
    change T.piecewise N id z=L z
    rw [piecewise_eq_of_mem T N id hzT]
    exact piecewise_eq_of_mem S L M hzS
  have hΩM : ∀z:ℂ,c<‖z‖→‖z‖<ρ→Ω z=M z := by
    intro z hz hz'
    have hzS : z∉S := fun he=>not_le_of_gt hz (mem_closedBall_zero_iff.mp he)
    have hzT : z∈T := mem_closedBall_zero_iff.mpr hz'.le
    change T.piecewise N id z=M z
    rw [piecewise_eq_of_mem T N id hzT]
    exact piecewise_eq_of_notMem S L M hzS
  have hΩout : ∀z:ℂ,ρ≤‖z‖→Ω z=z := by
    intro z hz
    rcases lt_or_eq_of_le hz with hlt|he
    · have hzT : z∉T := fun hz=>not_le_of_gt hlt (mem_closedBall_zero_iff.mp hz)
      exact piecewise_eq_of_notMem T N id hzT
    · have hzT : z∈T := mem_closedBall_zero_iff.mpr he.ge
      change T.piecewise N id z=z
      rw [piecewise_eq_of_mem T N id hzT]
      exact hNouter z he.symm
  have hKinside : K⊆ball (0:ℂ) ρ := image_subset_iff.mpr (fun _ hz=>hmap (closedBall_subset_ball hr hz))
  have hΩK : ∀z:ℂ,‖z‖≤c→Ω z∈K := by
    intro z hz
    rw [hΩL z hz]
    exact ⟨z/(c:ℂ),mem_closedBall_zero_iff.mpr (hnorm z ▸ (div_le_one hc).mpr hz),rfl⟩
  have hXscale : ∀z:ℂ,c<‖z‖→‖z‖<ρ→z/(c:ℂ)∈roundAnnulus b := by
    intro z hz hz'
    change 1<‖z/(c:ℂ)‖ ∧ ‖z/(c:ℂ)‖<Real.exp (2*Real.pi*b)
    rw [hnorm,←hratio]
    exact ⟨(one_lt_div hc).mpr hz,(div_lt_div_iff_of_pos_right hc).mpr hz'⟩
  have hΩX : ∀z:ℂ,c<‖z‖→‖z‖<ρ→Ω z∈X := by
    intro z hz hz'
    rw [hΩM z hz hz']
    exact hGb.mapsTo (hXscale z hz hz')
  have hΩin : ∀z:ℂ,‖z‖<ρ→‖Ω z‖<ρ := by
    intro z hz
    by_cases hc':‖z‖≤c
    · exact mem_ball_zero_iff.mp (hKinside (hΩK z hc'))
    · exact mem_ball_zero_iff.mp (hΩX z (lt_of_not_ge hc') hz).1
  have hΩinj : Injective Ω := by
    intro z w he
    by_cases hz:ρ≤‖z‖
    · by_cases hw:ρ≤‖w‖
      · rwa [hΩout z hz,hΩout w hw] at he
      · have hm := hΩin w (lt_of_not_ge hw)
        rw [←he,hΩout z hz] at hm
        linarith
    · by_cases hw:ρ≤‖w‖
      · have hm := hΩin z (lt_of_not_ge hz)
        rw [he,hΩout w hw] at hm
        linarith
      · have hz' := lt_of_not_ge hz
        have hw' := lt_of_not_ge hw
        by_cases hzc:‖z‖≤c <;> by_cases hwc:‖w‖≤c
        · rw [hΩL z hzc,hΩL w hwc] at he
          exact (div_left_inj' hc0).mp (hi (hLmap (mem_closedBall_zero_iff.mpr hzc)) (hLmap (mem_closedBall_zero_iff.mpr hwc)) he)
        · have hk := hΩK z hzc
          rw [he] at hk
          exact False.elim ((hΩX w (lt_of_not_ge hwc) hw').2 hk)
        · have hk := hΩK w hwc
          rw [←he] at hk
          exact False.elim ((hΩX z (lt_of_not_ge hzc) hz').2 hk)
        · rw [hΩM z (lt_of_not_ge hzc) hz',hΩM w (lt_of_not_ge hwc) hw'] at he
          exact (div_left_inj' hc0).mp (hGb.injOn (hXscale z (lt_of_not_ge hzc) hz') (hXscale w (lt_of_not_ge hwc) hw') he)
  have hΩsur : Surjective Ω := by
    intro y
    by_cases hy:ρ≤‖y‖
    · exact ⟨y,hΩout y hy⟩
    · have hy' := lt_of_not_ge hy
      by_cases hk:y∈K
      · obtain ⟨w,hw,hew⟩ := hk
        let z := (c:ℂ)*w
        have hz : ‖z‖≤c := by
          simp only [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
          nlinarith [mem_closedBall_zero_iff.mp hw]
        refine ⟨z,?_⟩
        rw [hΩL z hz]
        change m ((c:ℂ)*w/(c:ℂ))=y
        rw [mul_comm,mul_div_cancel_right₀ _ hc0,hew]
      · obtain ⟨w,hw,hew⟩ := hGb.surjOn ⟨mem_ball_zero_iff.mpr hy',hk⟩
        let z := (c:ℂ)*w
        have hz : c<‖z‖ ∧ ‖z‖<ρ := by
          simp only [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
          exact ⟨by nlinarith [hw.1],by rw [←hscale]; exact mul_lt_mul_of_pos_left hw.2 hc⟩
        refine ⟨z,?_⟩
        rw [hΩM z hz.1 hz.2]
        change G ((c:ℂ)*w/(c:ℂ))=y
        rw [mul_comm,mul_div_cancel_right₀ _ hc0,hew]
  have hproper : IsProperMap Ω := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hΩc,?_⟩
    intro C hC
    apply (isCompact_closedBall (0:ℂ) ρ).union hC |>.of_isClosed_subset (hC.isClosed.preimage hΩc)
    intro z hz
    by_cases hzρ:‖z‖≤ρ
    · exact Or.inl (mem_closedBall_zero_iff.mpr hzρ)
    · exact Or.inr (show z∈C from by change Ω z∈C at hz; rwa [hΩout z (le_of_lt (lt_of_not_ge hzρ))] at hz)
  have hΩhome : IsHomeomorph Ω :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hΩc,hproper.isClosedMap,hΩinj,hΩsur⟩
  exact ⟨Ω,hΩhome,hΩL,hΩM,hΩout⟩

end GeneralMultibrot.ActualAmbientInterpolation

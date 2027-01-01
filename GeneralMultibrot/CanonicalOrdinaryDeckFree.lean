/-
Private general-degree Multibrot. A genuine deck transformation cannot
fix an actual ordinary marked ideal point unless it is identity. The
true lower-line homeomorphism of the end lifts fixes the particular
ordinary coordinate. This is the missing self-nonoverlap ingredient for
actual HP geodesic representatives, not an assumed action at ideal ends.
-/
module
public import GeneralMultibrot.CanonicalActualHPDeck
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity

@[expose] public section
open Set Filter Topology Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

theorem HPOrdinaryPoint.inverse_limit {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {base : ι} {x : ℝ} (m : HPOrdinaryPoint H base x) :
    Tendsto (m.T'∘sl (h base)) (𝓝[upperHP] (x:ℂ))
      (𝓝[S (h m.e)] (m.mark:ℂ)) := by
  letI := real_neBot (h m.e) (H.pos _) m.mark
  rcases H.dich m.L with hN|⟨hef,n,hn⟩
  · let a : Arc P h := ⟨base,m.e,m.T',m.T,m.L.symm,hN.symm m.L (H.pos base)⟩
    obtain ⟨r,rc,ra,rm,rl,rl'⟩ := actual_far_boundary_both H a
    have hS := (rl m.mark).mono_right nhdsWithin_le_nhds
    have h1 := (se_diff (h base)).continuous.continuousAt.tendsto.comp hS
    change Tendsto (se (h base)∘m.T) _
      (𝓝 (se (h base) ((r m.mark:ℂ)+h base*I))) at h1
    rw [show se (h base) ((r m.mark:ℂ)+h base*I)=(farMark (h base) r m.mark:ℂ)
      from exp_up (H.pos base) _] at h1
    have hEq : (x:ℂ)=(farMark (h base) r m.mark:ℂ) := tendsto_nhds_unique m.lim h1
    have heq : (𝓝[upperHP] (x:ℂ))=𝓝[upperHP] (farMark (h base) r m.mark:ℂ) := congrArg (fun z : ℂ=>𝓝[upperHP] z) hEq
    rw [heq]
    exact (rl' m.mark).comp (sl_farMark (H.pos base) r m.mark)
  · have hn' : ∀ z∈S (h base),m.T' z=z-n := by
      intro z hz
      have hh := m.L.r z hz
      rw [hn _ (m.L.m' hz)] at hh
      linear_combination hh
    have hT : Tendsto m.T (𝓝[S (h m.e)] (m.mark:ℂ)) (𝓝 ((m.mark+(n:ℝ)):ℂ)) := by
      have hh : Tendsto (fun z : ℂ=>z+n) (𝓝[S (h m.e)] (m.mark:ℂ)) (𝓝 ((m.mark:ℂ)+n)) :=
        ((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      push_cast
      exact hh.congr' (eventually_mem_nhdsWithin.mono fun z hz=>(hn z hz).symm)
    have h1 := (se_diff (h base)).continuous.continuousAt.tendsto.comp hT
    change Tendsto (se (h base)∘m.T) _ (𝓝 (se (h base) ((m.mark+(n:ℝ)):ℂ))) at h1
    rw [show se (h base) ((m.mark+(n:ℝ)):ℂ)=(lowerMark (h base) (m.mark+(n:ℝ)):ℂ) by
      unfold se lowerMark
      push_cast; rfl] at h1
    have hx := tendsto_nhds_unique m.lim h1
    have hF : (𝓝[upperHP] (x:ℂ))=𝓝[upperHP] (lowerMark (h base) (m.mark+(n:ℝ)):ℂ) :=
      congrArg (fun z : ℂ=>𝓝[upperHP] z) hx
    have hu : Tendsto (sl (h base)) (𝓝[upperHP] (x:ℂ)) (𝓝[S (h base)] ((m.mark+(n:ℝ)):ℂ)) := by
      rw [hF]
      have e := sl_lowerMark (H.pos base) (m.mark+(n:ℝ))
      push_cast at e ⊢
      exact e
    have h2 := ((hu.mono_right nhdsWithin_le_nhds).sub_const (n:ℂ))
    have he : ((m.mark+(n:ℝ)):ℂ)-(n:ℂ)=(m.mark:ℂ) := by push_cast;ring
    rw [he] at h2
    have h3 : Tendsto (m.T'∘sl (h base)) (𝓝[upperHP] (x:ℂ)) (𝓝 (m.mark:ℂ)) :=
      h2.congr' ((hu.eventually_mem self_mem_nhdsWithin).mono fun z hz=>(hn' _ hz).symm)
    exact tendsto_nhdsWithin_iff.mpr ⟨h3,eventually_mem_nhdsWithin.mono
      fun _ hz=>m.L.m' (sl_maps (H.pos _) hz)⟩

/-- A real deck transformation of the actual canonical cover fixing an
ordinary ideal point is identity, by conjugating it into that end's
own annular cover and using exact low-boundary translation. -/
theorem actual_HP_deck_fix_ordinary {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) {base : ι} {x : ℝ} (m : HPOrdinaryPoint H base x)
    {T T' : ℂ→ℂ} (L : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d)
    (hfix : (a*x+b)/(c*x+d)=x) :
    ∀ z∈upperHP,realMobius a b c d z=z := by
  obtain ⟨hn,_⟩ := actual_ordinary_HP_deck_mark H m L M
  have hcd : c≠0 ∨ d≠0 := by
    by_contra! He
    obtain ⟨hc,hd⟩ := He
    have hdet := M.det
    simp [hc,hd] at hdet
  have hM : ∀ z∈upperHP,realMobius a b c d z=se (h base) (T (sl (h base) z)) := by
    intro z hz
    have he := M.eq _ (sl_maps (H.pos _) hz)
    change se (h base) (T (sl (h base) z))*((c:ℂ)*se (h base) (sl (h base) z)+d)=(a:ℂ)*se (h base) (sl (h base) z)+b at he
    rw [se_sl (H.pos _) hz] at he
    exact (div_eq_iff (realMobius_den hcd hz)).mpr he.symm
  have hnx : (c:ℂ)*x+d≠0 := by exact_mod_cast hn
  have hmc : ContinuousAt (realMobius a b c d) (x:ℂ) := by unfold realMobius;fun_prop (disch:=assumption)
  have he : realMobius a b c d (x:ℂ)=(x:ℂ) := by
    dsimp [realMobius]
    exact_mod_cast hfix
  have hML : Tendsto (realMobius a b c d) (𝓝[upperHP] (x:ℂ)) (𝓝[upperHP] (x:ℂ)) := by
    have he' : Tendsto (realMobius a b c d) (𝓝[upperHP] (x:ℂ)) (𝓝 (realMobius a b c d (x:ℂ))) := hmc.tendsto.mono_left nhdsWithin_le_nhds
    rw [he] at he'
    exact tendsto_nhdsWithin_iff.mpr ⟨he',eventually_mem_nhdsWithin.mono
      (fun z hz=>realMobius_maps (by rw [M.det];norm_num) hz)⟩
  have hm : Tendsto (se (h base)∘m.T) (𝓝[S (h m.e)] (m.mark:ℂ)) (𝓝[upperHP] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨m.lim,eventually_mem_nhdsWithin.mono fun z hz=>se_maps (H.pos _) (m.L.m hz)⟩
  let A := (m.L.trans L).trans m.L.symm
  let C : ℂ→ℂ := m.T'∘T∘m.T
  have hlim : Tendsto C (𝓝[S (h m.e)] (m.mark:ℂ)) (𝓝[S (h m.e)] (m.mark:ℂ)) := by
    have e' := m.inverse_limit.comp (hML.comp hm)
    refine e'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change m.T' (sl (h base) (realMobius a b c d (se (h base) (m.T z))))=m.T' (T (m.T z))
    rw [hM _ (se_maps (H.pos _) (m.L.m hz)),sl_se (H.pos _) (m.L.m hz),
      sl_se (H.pos _) (L.m (m.L.m hz))]
  rcases H.dich A with hN|⟨_,n,hnC⟩
  · letI := real_neBot (h m.e) (H.pos _) m.mark
    have hNear : ∀ᶠ z in 𝓝[S (h m.e)] (m.mark:ℂ),z∈S (h m.e/2) := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (m.mark:ℂ).im<h m.e/2 by simpa using half_pos (H.pos _)))).filter_mono nhdsWithin_le_nhds]
        with z hz hzi
      exact ⟨hz.1,hzi⟩
    obtain ⟨z,hz,hcz⟩ := (hNear.and (hlim.eventually hNear)).exists
    exact False.elim (hN z hz hcz)
  · have hT : Tendsto C (𝓝[S (h m.e)] (m.mark:ℂ)) (𝓝 ((m.mark:ℂ)+n)) :=
      (((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun z hz=>(hnC z hz).symm)
    letI := real_neBot (h m.e) (H.pos _) m.mark
    have he := tendsto_nhds_unique hT (hlim.mono_right nhdsWithin_le_nhds)
    have hn0 : (n:ℂ)=0 := add_left_cancel (he.trans (add_zero _).symm)
    have hnZ : n=0 := by exact_mod_cast hn0
    have hID : ∀ z∈S (h base),T z=z := by
      intro z hz
      have hh := hnC _ (m.L.m' hz)
      change m.T' (T (m.T (m.T' z)))=m.T' z+n at hh
      rw [m.L.r z hz,hnZ,Int.cast_zero,add_zero] at hh
      have hh' := congrArg m.T hh
      rwa [m.L.r _ (L.m hz),m.L.r z hz] at hh'
    intro z hz
    rw [hM z hz,hID _ (sl_maps (H.pos _) hz),se_sl (H.pos _) hz]

end GeneralMultibrot.CanonicalIdeal

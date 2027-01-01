/-
Private general-degree Multibrot. Actual ordinary ideal point
identification for different end-cover transitions; shared finite point
forces the same marked end with an integer lower-coordinate translation.
The chosen midpoint of each ordinary side therefore has coherent deck
meaning, rather than depending on an independent arbitrary phase.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryDeckFree

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

noncomputable def hpEndMark {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {e f : ι} {T T' : ℂ→ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') (x : ℝ) : ℝ :=
  Classical.choose (actual_ordinary_HP_point_finite H L x)

def hpEndOrdinaryPoint {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {e f : ι} {T T' : ℂ→ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') (x : ℝ) :
    HPOrdinaryPoint H f (hpEndMark H L x) :=
  ⟨e,T,T',L,x,(Classical.choose_spec (actual_ordinary_HP_point_finite H L x)).1,
    (Classical.choose_spec (actual_ordinary_HP_point_finite H L x)).2⟩

lemma hpEndMark_unique {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {e f : ι} {T T' : ℂ→ℂ} (L : Lift (P e) (P f) (h e) (h f) T T')
    (x u : ℝ) (hu : Tendsto (se (h f)∘T) (𝓝[S (h e)] (x:ℂ)) (𝓝 (u:ℂ))) :
    hpEndMark H L x=u := by
  letI := real_neBot (h e) (H.pos _) x
  have hlim : Tendsto (se (h f)∘T) (𝓝[S (h e)] (x:ℂ)) (𝓝 (hpEndMark H L x:ℂ)) :=
    (hpEndOrdinaryPoint H L x).lim
  exact ofReal_injective (tendsto_nhds_unique hlim hu)

theorem hpEndMark_order {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {e f : ι} {T T' : ℂ→ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') :
    Continuous (hpEndMark H L) ∧ StrictMono (hpEndMark H L) := by
  rcases H.dich L with hN|⟨hef,n,hn⟩
  · let a : Arc P h := ⟨f,e,T',T,L.symm,hN.symm L (H.pos _)⟩
    obtain ⟨r,rc,ra,rm,rl⟩ := actual_far_boundary H a
    have he : hpEndMark H L=farMark (h f) r := by
      funext x
      apply hpEndMark_unique
      have e := (se_diff (h f)).continuous.continuousAt.tendsto.comp ((rl x).mono_right nhdsWithin_le_nhds)
      change Tendsto (se (h f)∘T) _ (𝓝 (se (h f) ((r x:ℂ)+h f*I))) at e
      rw [show se (h f) ((r x:ℂ)+h f*I)=(farMark (h f) r x:ℂ) from exp_up (H.pos f) _] at e
      exact e
    rw [he]
    exact ⟨farMark_cont _ rc,farMark_mono (H.pos _) ra⟩
  · have he : hpEndMark H L=fun x=>lowerMark (h f) (x+n) := by
      funext x
      apply hpEndMark_unique
      have hT : Tendsto T (𝓝[S (h e)] (x:ℂ)) (𝓝 ((x:ℂ)+n)) :=
        (((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
          (eventually_mem_nhdsWithin.mono fun _ hz=>(hn _ hz).symm)
      have e := (se_diff (h f)).continuous.continuousAt.tendsto.comp hT
      change Tendsto (se (h f)∘T) _ (𝓝 (se (h f) ((x:ℂ)+n))) at e
      rw [show se (h f) ((x:ℂ)+n)=(lowerMark (h f) (x+n):ℂ) by
        unfold se lowerMark;push_cast;rfl] at e
      exact e
    rw [he]
    exact ⟨(lowerMark_cont _).comp (continuous_id.add continuous_const),
      fun _ _ hz=>lowerMark_mono (H.pos _) (by linarith)⟩

/-- Two actual ordinary mark lifts meeting at one finite ideal point
are the same ordinary end, up to one integer translation in its
actual marked lower chart. The global cover transitions match
identically, and the original two real coordinates differ by exactly
that integer. -/
theorem actual_shared_HP_ordinary_point {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) {base : ι} {x : ℝ}
    (m₁ m₂ : HPOrdinaryPoint H base x) :
    m₁.e=m₂.e ∧ ∃ n : ℤ,m₂.mark=m₁.mark+n ∧
      ∀ z∈S (h m₁.e),m₁.T z=m₂.T (z+n) := by
  let L := m₁.L.trans m₂.L.symm
  have h1 : Tendsto (se (h base)∘m₁.T) (𝓝[S (h m₁.e)] (m₁.mark:ℂ)) (𝓝[upperHP] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨m₁.lim,eventually_mem_nhdsWithin.mono fun z hz=>se_maps (H.pos _) (m₁.L.m hz)⟩
  have h2 := m₂.inverse_limit.comp h1
  have hLim : Tendsto (m₂.T'∘m₁.T) (𝓝[S (h m₁.e)] (m₁.mark:ℂ))
      (𝓝[S (h m₂.e)] (m₂.mark:ℂ)) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change m₂.T' (sl (h base) (se (h base) (m₁.T z)))=m₂.T' (m₁.T z)
    rw [sl_se (H.pos _) (m₁.L.m hz)]
  rcases H.dich L with hN|⟨he,n,hn⟩
  · letI := real_neBot (h m₁.e) (H.pos _) m₁.mark
    have hNear₁ : ∀ᶠ z in 𝓝[S (h m₁.e)] (m₁.mark:ℂ),z∈S (h m₁.e/2) := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (m₁.mark:ℂ).im<h m₁.e/2 by simpa using half_pos (H.pos _)))).filter_mono nhdsWithin_le_nhds]
        with z hz hzi
      exact ⟨hz.1,hzi⟩
    have hNear₂ : ∀ᶠ z in 𝓝[S (h m₂.e)] (m₂.mark:ℂ),z∈S (h m₂.e/2) := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (m₂.mark:ℂ).im<h m₂.e/2 by simpa using half_pos (H.pos _)))).filter_mono nhdsWithin_le_nhds]
        with z hz hzi
      exact ⟨hz.1,hzi⟩
    obtain ⟨z,hz,hcz⟩ := (hNear₁.and (hLim.eventually hNear₂)).exists
    exact False.elim (hN z hz hcz)
  · letI := real_neBot (h m₁.e) (H.pos _) m₁.mark
    have he' : Tendsto (m₂.T'∘m₁.T) (𝓝[S (h m₁.e)] (m₁.mark:ℂ))
        (𝓝 ((m₁.mark:ℂ)+n)) :=
      (((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun z hz=>(hn z hz).symm)
    have eq := tendsto_nhds_unique (hLim.mono_right nhdsWithin_le_nhds) he'
    refine ⟨he,n,?_,fun z hz=>?_⟩
    · have ee := congrArg Complex.re eq
      simpa using ee
    have h := congrArg m₂.T (hn z hz)
    rwa [m₂.L.r _ (m₁.L.m hz)] at h

/-- Transferring a physical ordinary end parameter by a true deck
changes the common HP coordinate by exactly its real Möbius formula. -/
theorem hpEndMark_deck_eq {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) {e base : ι}
    {U U' T T' : ℂ→ℂ} (L : Lift (P e) (P base) (h e) (h base) U U')
    (D : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) (x : ℝ) :
    c*hpEndMark H L x+d≠0 ∧ hpEndMark H (L.trans D) x=
      (a*hpEndMark H L x+b)/(c*hpEndMark H L x+d) := by
  have hn := (actual_ordinary_HP_deck_mark H (hpEndOrdinaryPoint H L x) D M).1
  let p := hpEndMark H L x
  let q := hpEndMark H (L.trans D) x
  let f : ℂ→ℂ := se (h base)∘U
  let g : ℂ→ℂ := se (h base)∘T∘U
  let H₀ := 𝓝[S (h e)] (x:ℂ)
  have hf : Tendsto f H₀ (𝓝 (p:ℂ)) := (hpEndOrdinaryPoint H L x).lim
  have hg : Tendsto g H₀ (𝓝 (q:ℂ)) := (hpEndOrdinaryPoint H (L.trans D) x).lim
  have h1 := hg.mul ((hf.const_mul (c:ℂ)).add_const (d:ℂ))
  have h2 := (hf.const_mul (a:ℂ)).add_const (b:ℂ)
  have hEq : (fun z=>g z*(c*f z+d))=ᶠ[H₀](fun z=>a*f z+b) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.eq _ (L.m hz)
  letI := real_neBot (h e) (H.pos _) x
  have he := tendsto_nhds_unique (h1.congr' hEq) h2
  refine ⟨hn,(eq_div_iff hn).mpr ?_⟩
  have he' := congrArg Complex.re he
  simpa using he'

end GeneralMultibrot.CanonicalIdeal

/- SPDX-License-Identifier: Apache-2.0
Genuine local boundary-access persistence for arbitrary unicritical degree.
Based on pinned Kurik Centers.lean Root.local_paths (Lemma 10.3),
but no global closed half-plane chart is assumed, including at the
parabolic root. The positive-side marked limit and actual open-family
conjugacy are explicit geometric inputs. Real inverse paths, their
physical repelling root landing, and joint endpoint continuity are proved. -/
module
public import GeneralMultibrot.SatelliteMovingKoenigsWalk
public import GeneralMultibrot.SatellitePhysicalMovingTails

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteRootRealExpansion
open GeneralMultibrot.SatelliteRootAccessNonfixed GeneralMultibrot.SatelliteMovingRealInverse
open GeneralMultibrot.SatelliteMovingAccessWalk GeneralMultibrot.SatelliteMovingKoenigsWalk
open GeneralMultibrot.SatellitePhysicalMovingTails GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteActualLocalPaths
noncomputable section
open scoped Classical
set_option maxHeartbeats 4000000

/-- Local access existence across an actual parabolic parameter path.
The source `P_s` is the `m`-fold normalized positive/negative return
on the true half-plane, holomorphic jointly near the finite real mark.
Only positive-side marked *physical limits* are required. The physical
closed-up access is continuous throughout a two-sided interval, with
genuine landing at the continued periodic point. -/
theorem actual_local_paths {d n m : ℕ} (hd : 2≤d) (hn : 0<n) (hm : 0<m)
    {c : ℝ→ℂ} (hc : ContinuousOn c (Icc (-1) 1))
    {Φ P : ℝ→ℂ→ℂ} (hRoot : Conf (Φ 0) (fatouComponent d (c 0) 0))
    (hRootConj : ∀ z∈Hp,(criticalIter d (c 0))^[n] (Φ 0 z)=Φ 0 (rootHalfPlaneModel d z))
    (hJoint : ContinuousOn (fun q : ℝ × ℂ => Φ q.1 q.2) (Ioo (-1) 1×ˢHp))
    (hConj : ∀ s∈Ioo (-1:ℝ) 1,∀ z∈Hp,(criticalIter d (c s))^[m*n] (Φ s z)=Φ s (P s z))
    (hP0 : P 0=(rootHalfPlaneModel d)^[m])
    {v : ℂ} (hv : v.im=0) (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v)≠0)
    (hFix : (rootHalfPlaneModel d)^[m] v=v) (hNotFix : rootHalfPlaneModel d v≠v)
    (hNice : Nice P v)
    (hReal : ∀ s∈Ioo (-1:ℝ) 1,∀ w:ℂ,w.im=0→(P s w).im=0)
    (hcyc : ∀ y : ℂ,∀ l : ℕ,0<l→(criticalIter d (c 0))^[l] y=y→
      1<‖deriv ((criticalIter d (c 0))^[l]) y‖ ∨ (criticalIter d (c 0))^[n] y=y)
    {x : ℝ→ℂ} (hxC : ContinuousOn x (Icc (-1) 1))
    (hxF : ∀ s∈Icc (-1:ℝ) 1,(criticalIter d (c s))^[m*n] (x s)=x s)
    (U : Ultrafilter ℝ) (hU : (U:Filter ℝ)≤𝓝[>] (0:ℝ))
    {vs : ℝ→ℂ} (hvs : Tendsto vs U (𝓝 v))
    (hMark : ∀ᶠ s in (U:Filter ℝ),P s (vs s)=vs s ∧ Tendsto (Φ s) (𝓝[Hp] (vs s)) (𝓝 (x s)))
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0,δ<1 ∧ ∃ ϖ : ℝ→ℝ→ℂ,
      ContinuousOn (fun q:ℝ × ℝ => ϖ q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 1) ∧
      (∀ s∈Ioo (-δ) δ,(∀ t∈Icc (0:ℝ) 1,‖ϖ s t-v‖<ε) ∧
        (∀ t∈Ico (0:ℝ) 1,0<(ϖ s t).im) ∧ (ϖ s 1).im=0) ∧
      ϖ 0 1=v ∧
      ContinuousOn (fun q : ℝ × ℝ => if q.2<1 then Φ q.1 (ϖ q.1 q.2) else x q.1) (Ioo (-δ) δ×ˢ Icc 0 1) := by
  obtain ⟨M,_,hM,hDer⟩ := root_model_iterate_expansion hd hv hPole
  have hM1 := hM hm
  have hDerP : HasDerivAt (P 0) (M:ℂ) v := by rwa [hP0]
  have hFixP : P 0 v=v := by rwa [hP0]
  obtain ⟨h,r,δ₁,hr,hδ₁,W⟩ := exists_Inv hNice hDerP hM1 hFixP (show 0<min (ε/2) (1/2) by positivity)
  have hrε : r≤ε/2 := hr.trans (min_le_left _ _)
  have hδ₁1 : δ₁≤1/2 := hδ₁.trans (min_le_right _ _)
  obtain ⟨χ,D,hD,ρ,hρ,p,hχ,hχ0,hχD,hχI,hAccess,hRec,hp,hRep,hLim⟩ :=
    actual_root_repelling_access hd hn hm hRoot hRootConj hv hPole hFix hNotFix hcyc
  have hRecP : ∀ t∈Ioo (0:ℝ) ρ,P 0 (v+χ (((t/D:ℝ):ℂ)*I))=v+χ ((t:ℂ)*I) := by
    intro t ht;rw [hP0];exact hRec t ht
  obtain ⟨δ₂,hδ₂,hδ₂le,u,B,θ,S,hWalk0,hθ⟩ := actual_koenigs_walk W hχ hχ0 hD hρ hAccess hRecP
  let A := Ioo (-δ₂) δ₂
  have W₂ := restrict_inv W hδ₂ hδ₂le
  have h002 : (0:ℝ)∈A := ⟨by linarith,hδ₂⟩
  have hA1 : A⊆Ioo (-1:ℝ) 1 := by
    intro s hs;exact ⟨by linarith [hs.1,hδ₂le],by linarith [hs.2,hδ₂le]⟩
  have hAI : A⊆Icc (-1:ℝ) 1 := hA1.trans Ioo_subset_Icc_self
  have hReal₂ : ∀ s∈A,∀ w:ℂ,w.im=0→(P s w).im=0 := fun s hs => hReal s (hA1 hs)
  have hExists : ∀ s:ℝ,∃ z:ℂ,s∈A→z∈closedBall v r∧h s z=z := by
    intro s;by_cases hs:s∈A
    · obtain ⟨z,hz,hF⟩ := W₂.exists_fix hs
      exact ⟨z,fun _ => ⟨hz,hF⟩⟩
    · exact ⟨0,fun h => False.elim (hs h)⟩
  choose z hz using hExists
  have hzP : ∀ s∈A,P s (z s)=z s := by
    intro s hs
    have hh := W₂.inv s hs (z s) (hz s hs).1
    rwa [(hz s hs).2] at hh
  have hzR : ∀ s∈A,(z s).im=0 := fun s hs => W₂.fix_im hv hReal₂ hs (hz s hs).1 (hzP s hs)
  have hz0 : z 0=v := W₂.fix_unique h002 (hz 0 h002).1 (mem_closedBall_self W.r_pos.le) (hzP 0 h002) hFixP
  have hWalkMem (s : ℝ) (hs : s∈A) (τ : ℝ) (hτ : 0≤τ) : walk h B s τ∈closedBall v r := walk_mem W₂ S hs hτ
  have hWalkHp (s : ℝ) (hs : s∈A) (τ : ℝ) (hτ : 0≤τ) : walk h B s τ∈Hp := walk_im W₂ S hv hReal₂ hs hτ
  have hWalkLim (s : ℝ) (hs : s∈A) : Tendsto (walk h B s) atTop (𝓝 (z s)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T,_,hT⟩ := walk_lim W₂ S hη
    exact ⟨T,fun τ hτ => by rw [dist_eq_norm];exact hT s hs (z s) (hz s hs).1 (hz s hs).2 τ hτ⟩
  let γ : ℝ→ℝ→ℂ := fun s τ => Φ s (walk h B s τ)
  have hγC : ContinuousOn (fun q : ℝ × ℝ => γ q.1 q.2) (A×ˢ Ici 0) := by
    exact hJoint.comp (f:=fun q:ℝ × ℝ => (q.1,walk h B q.1 q.2))
      (continuousOn_fst.prodMk (walk_cont W₂ S)) (fun q hq => ⟨hA1 hq.1,hWalkHp _ hq.1 _ hq.2⟩)
  have hγF : ∀ s∈A,∀ τ:ℝ,0≤τ→(criticalIter d (c s))^[m*n] (γ s (τ+1))=γ s τ := by
    intro s hs τ hτ
    change (criticalIter d (c s))^[m*n] (Φ s (walk h B s (τ+1)))=Φ s (walk h B s τ)
    rw [hConj s (hA1 hs) _ (hWalkHp s hs _ (by linarith)),walk_step W₂ S hs hτ]
  have hγ0 : Tendsto (γ 0) atTop (𝓝 p) := by
    apply (hLim.comp hθ).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with τ hτ
    change Φ 0 (v+χ (((θ τ:ℝ):ℂ)*I))=Φ 0 (walk h B 0 τ)
    rw [hWalk0 τ hτ]
  have hc0 : ContinuousWithinAt c A 0 := (hc 0 (by norm_num)).mono hAI
  have hc0' : ContinuousAt c 0 := (hc 0 (by norm_num)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hx0' : ContinuousAt x 0 := (hxC 0 (by norm_num)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hTail := tails (d:=d) h002 hc0 hp hRep hγC hγF hγ0
  have hU0 : (U:Filter ℝ)≤𝓝 0 := hU.trans nhdsWithin_le_nhds
  have hPositiveLanding : ∀ᶠ s in (U:Filter ℝ),s∈A ∧ Tendsto (γ s) atTop (𝓝 (x s)) := by
    filter_upwards [hMark,hvs.eventually (closedBall_mem_nhds v W.r_pos),hU0 (Ioo_mem_nhds h002.1 h002.2)] with s hmark hvsB hs
    refine ⟨hs,?_⟩
    have he : vs s=z s := W₂.fix_unique hs hvsB (hz s hs).1 hmark.1 (hzP s hs)
    have ht : Tendsto (walk h B s) atTop (𝓝[Hp] (vs s)) := by
      rw [he]
      exact tendsto_nhdsWithin_iff.mpr ⟨hWalkLim s hs,(eventually_ge_atTop (0:ℝ)).mono fun τ hτ => hWalkHp s hs τ hτ⟩
    exact hmark.2.comp ht
  have hx0 : x 0=p := by
    refine tendsto_nhds_unique (hx0'.tendsto.mono_left hU0) ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨e,he,T,_,hT⟩ := hTail η hη
    filter_upwards [hPositiveLanding,hU0 (Ioo_mem_nhds (show -e<0 by linarith) he)] with s hs hse
    obtain ⟨y,hy,hyF,hyL,hyBound⟩ := hT s hs.1 (by simpa using abs_lt.mpr hse)
    have heq := tendsto_nhds_unique hs.2 hyL
    rw [heq]
    exact mem_ball.mp hy
  obtain ⟨a,ha,hUnique⟩ := repel_unique (d:=d) hp hRep
  obtain ⟨b,hb,T,_,hTa⟩ := hTail a ha
  have hDerC : ContinuousAt (fun s:ℝ => ‖deriv ((criticalIter d (c s))^[m*n]) (x s)‖) 0 :=
    (((continuous_iter_deriv d (m*n)).continuousAt (x:=(c 0,x 0))).comp (f:=fun s:ℝ => (c s,x s)) (hc0'.prodMk hx0')).norm
  have hNear : ∀ᶠ s:ℝ in 𝓝 0,‖c s-c 0‖<a ∧ ‖x s-p‖<a ∧ 1<‖deriv ((criticalIter d (c s))^[m*n]) (x s)‖ := by
    have h1 := hc0'.tendsto.eventually (ball_mem_nhds (c 0) ha)
    have h2 := hx0'.tendsto.eventually (ball_mem_nhds (x 0) ha)
    have h3 := hDerC.tendsto.eventually (Ioi_mem_nhds (by rwa [hx0]))
    filter_upwards [h1,h2,h3] with s h1 h2 h3
    exact ⟨mem_ball_iff_norm.mp h1,by rw [hx0] at h2;exact mem_ball_iff_norm.mp h2,h3⟩
  obtain ⟨e,he,heB⟩ := Metric.mem_nhds_iff.mp hNear
  let δ' := min δ₂ (min b e)
  have hδ' : 0<δ' := by dsimp [δ'];positivity
  have hδ'₂ : δ'≤δ₂ := min_le_left _ _
  have hδ'b : δ'≤b := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'e : δ'≤e := (min_le_right _ _).trans (min_le_right _ _)
  let A' := Ioo (-δ') δ'
  have hA'A : A'⊆A := Ioo_subset_Ioo (by linarith) hδ'₂
  have hLanding (s : ℝ) (hs : s∈A') : Tendsto (γ s) atTop (𝓝 (x s)) := by
    have hsB : |s|<b := abs_lt.mpr ⟨by linarith [hs.1],hs.2.trans_le hδ'b⟩
    have hsE : s∈ball (0:ℝ) e := by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ⟨by linarith [hs.1],hs.2.trans_le hδ'e⟩
    obtain ⟨y,hy,hyF,hyL,hyBound⟩ := hTa s (hA'A hs) (by simpa using hsB)
    have hxy := hUnique (c s) (heB hsE).1 (x s) (mem_ball_iff_norm.mpr (heB hsE).2.1) y hy (hxF s (hAI (hA'A hs))) hyF
    simpa [←hxy] using hyL
  have hgammaC' : ContinuousOn (fun q:ℝ × ℝ => γ q.1 q.2) (A'×ˢ Ici 0) := hγC.mono (prod_mono hA'A subset_rfl)
  have hgammaF' : ∀ s∈A',∀ τ:ℝ,0≤τ→(criticalIter d (c s))^[m*n] (γ s (τ+1))=γ s τ := fun s hs => hγF s (hA'A hs)
  have hPhysClose : ContinuousOn (fun q:ℝ × ℝ => if q.2<1 then γ q.1 (q.2/(1-q.2)) else x q.1) (A'×ˢ Icc 0 1) := by
    apply close_up hgammaC'
    intro s₀ hs₀ η hη
    have hsE : s₀∈ball (0:ℝ) e := by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ⟨by linarith [hs₀.1],hs₀.2.trans_le hδ'e⟩
    have hcs : ContinuousWithinAt c A' s₀ := (hc s₀ (hAI (hA'A hs₀))).mono (hA'A.trans hAI)
    have hRep' := (heB hsE).2.2
    obtain ⟨b',hb',T',_,hT'⟩ := tails (d:=d) hs₀ hcs (hxF s₀ (hAI (hA'A hs₀))) hRep' hgammaC' hgammaF' (hLanding s₀ hs₀) η hη
    exact ⟨b',hb',T',fun s hs hsd τ hτ => by obtain ⟨_,_,_,_,hB⟩:=hT' s hs hsd;exact mem_ball_iff_norm.mp (hB τ hτ)⟩
  let ϖ : ℝ→ℝ→ℂ := fun s t => if t<1 then walk h B s (t/(1-t)) else z s
  have hModelClose : ContinuousOn (fun q:ℝ × ℝ => ϖ q.1 q.2) (A'×ˢ Icc 0 1) :=
    (close_up (walk_cont W₂ S) (walk_unif W₂ S hz)).mono (prod_mono hA'A subset_rfl)
  have hδ'1 : δ'<1 := by linarith [hδ'₂,hδ₂le,hδ₁1]
  refine ⟨δ',hδ',hδ'1,ϖ,hModelClose,fun s hs => ⟨?_,?_,?_⟩,?_,?_⟩
  · intro t ht
    have hϖ : ϖ s t∈closedBall v r := by
      unfold ϖ;split_ifs with h
      · exact hWalkMem s (hA'A hs) _ (div_nonneg ht.1 (by linarith))
      · exact (hz s (hA'A hs)).1
    exact (mem_closedBall_iff_norm.mp hϖ).trans_lt (by linarith)
  · intro t ht
    change 0<(if t<1 then walk h B s (t/(1-t)) else z s).im
    rw [if_pos ht.2]
    exact hWalkHp s (hA'A hs) _ (div_nonneg ht.1 (by linarith [ht.2]))
  · simpa [ϖ] using hzR s (hA'A hs)
  · simp [ϖ,hz0]
  · apply hPhysClose.congr
    intro q hq
    by_cases h:q.2<1 <;> simp [ϖ,γ,h]

end
end GeneralMultibrot.SatelliteActualLocalPaths

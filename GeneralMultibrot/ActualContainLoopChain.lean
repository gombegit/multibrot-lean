/- Private all-degree Multibrot. True physical free homotopy has the required functorial and concatenation properties. Actual finite chains of bona fide holomorphic motions transport a marked smooth loop with uniform controlled hyperbolic length. Count is kept explicit for the separate actual navigation theorem. -/
module
public import GeneralMultibrot.ActualContainLoopMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.Slod
set_option maxHeartbeats 3600000

lemma free_map {Y Y':Set ℂ}{a b:ℝ→ℂ}(h:FreeHtpy Y a b){F:ℂ→ℂ}
    (hc:Continuous F)(hm:MapsTo F Y Y'):
    FreeHtpy Y' (fun t=>F (a t)) (fun t=>F (b t)):=by
  obtain ⟨G,Gc,Gm,Ga,Gb,Gloop⟩:=h
  exact ⟨F∘G,hc.comp_continuousOn Gc,hm.comp Gm,fun t ht=>by simp [Ga t ht],
    fun t ht=>by simp [Gb t ht],fun t ht=>by simp [Gloop t ht]⟩

lemma free_mono {Y Y':Set ℂ}{a b:ℝ→ℂ}(h:FreeHtpy Y a b)(hsub:Y⊆Y'):
    FreeHtpy Y' a b:=by
  obtain ⟨G,Gc,Gm,Ga,Gb,Gloop⟩:=h
  exact ⟨G,Gc,Gm.mono_right hsub,Ga,Gb,Gloop⟩

lemma free_refl {Y:Set ℂ}{a:ℝ→ℂ}(hc:ContinuousOn a (Icc 0 1))
    (hm:MapsTo a (Icc 0 1) Y)(h0:a 0=a 1):FreeHtpy Y a a:=by
  have him:MapsTo Complex.im (Icc (0:ℝ) 1 ×ℂ Icc 0 1) (Icc 0 1):=fun _ hz=>hz.2
  refine ⟨fun z=>a z.im,hc.comp continuous_im.continuousOn him,hm.comp him,?_,?_,?_⟩
  · intro t ht;simp
  · intro t ht;simp
  · intro t ht;simp [h0]

/-- Actual concatenation of two cylinder homotopies: paste the rescaled
closed squares at their common real middle boundary. -/
lemma free_trans {Y:Set ℂ}{a b c:ℝ→ℂ}(h:FreeHtpy Y a b)(h':FreeHtpy Y b c):
    FreeHtpy Y a c:=by
  classical
  obtain ⟨A,Ac,Am,Aa,Ab,Al⟩:=h
  obtain ⟨B,Bc,Bm,Ba,Bb,Bl⟩:=h'
  let Sq : Set ℂ := Icc (0:ℝ) 1 ×ℂ Icc 0 1
  let Left : Set ℂ := {z|z.re≤1/2}
  have hLeft:IsClosed Left:=isClosed_le continuous_re continuous_const
  have hRclosure:closure Leftᶜ⊆{z:ℂ|1/2≤z.re}:=
    closure_minimal (fun z hz => show 1/2≤z.re from le_of_lt (lt_of_not_ge (show ¬z.re≤1/2 from hz))) (isClosed_le continuous_const continuous_re)
  have hFr:∀z∈frontier Left,z.re=1/2:=by
    intro z hz
    have hle:z.re≤1/2:=by have hh:=frontier_subset_closure hz;rw [hLeft.closure_eq] at hh;exact hh
    have hge:1/2≤z.re:=hRclosure (frontier_subset_closure (by rwa [frontier_compl]))
    linarith
  let p:ℂ→ℂ:=fun z=>((2*z.re:ℝ):ℂ)+(z.im:ℂ)*I
  let q:ℂ→ℂ:=fun z=>((2*z.re-1:ℝ):ℂ)+(z.im:ℂ)*I
  have hp:Continuous p:=by dsimp [p];fun_prop
  have hq:Continuous q:=by dsimp [q];fun_prop
  have hpm:MapsTo p (Sq∩closure Left) Sq:=by
    intro z hz
    have hl:z.re≤1/2:=by have h:=hz.2;rw [hLeft.closure_eq] at h;exact h
    have hs:=hz.1
    refine ⟨?_,?_⟩
    · change (p z).re∈Icc (0:ℝ) 1
      rw [show (p z).re=2*z.re by simp [p]]
      exact ⟨by linarith [hs.1.1],by linarith⟩
    · dsimp [p];simpa using hs.2
  have hqm:MapsTo q (Sq∩closure Leftᶜ) Sq:=by
    intro z hz
    have hl:1/2≤z.re:=hRclosure hz.2
    have hs:=hz.1
    refine ⟨?_,?_⟩
    · change (q z).re∈Icc (0:ℝ) 1
      rw [show (q z).re=2*z.re-1 by simp [q]]
      exact ⟨by linarith,by linarith [hs.1.2]⟩
    · dsimp [q];simpa using hs.2
  let F:ℂ→ℂ:=fun z=>if z∈Left then A (p z) else B (q z)
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · exact ContinuousOn.if (p:=fun z=>z∈Left) (f:=fun z=>A (p z)) (g:=fun z=>B (q z))
      (fun z hz=>by
        have hmid:=hFr z hz.2
        have ep:p z=1+(z.im:ℂ)*I:=by dsimp [p];rw [hmid];norm_num
        have eq:q z=(z.im:ℂ)*I:=by dsimp [q];rw [hmid];norm_num
        rw [ep,eq,Ab _ hz.1.2,Ba _ hz.1.2])
      (Ac.comp hp.continuousOn hpm) (Bc.comp hq.continuousOn hqm)
  · intro z hz
    by_cases h:z∈Left
    · rw [show F z=A (p z) by simp [F,h]]
      exact Am (hpm ⟨hz,subset_closure h⟩)
    · rw [show F z=B (q z) by simp [F,h]]
      exact Bm (hqm ⟨hz,subset_closure h⟩)
  · intro t ht
    have hm:(t*I:ℂ)∈Left:=by norm_num [Left]
    rw [show F (t*I)=A (p (t*I)) by simp [F,hm]]
    simpa [p] using Aa t ht
  · intro t ht
    have hm:(1+t*I:ℂ)∉Left:=by norm_num [Left]
    rw [show F (1+t*I)=B (q (1+t*I)) by simp [F,hm]]
    convert Bb t ht using 2 <;> norm_num [q]
  · intro s hs
    by_cases hs':s≤1/2
    · have h1:(s:ℂ)∈Left:=by simpa [Left] using hs'
      have h2:((s:ℂ)+I)∈Left:=by simpa [Left] using hs'
      rw [show F ((s:ℂ)+I)=A (p ((s:ℂ)+I)) by simp [F,h2],show F s=A (p s) by simp [F,h1]]
      simpa [p] using Al (2*s) ⟨by linarith [hs.1],by linarith⟩
    · have h1:(s:ℂ)∉Left:=by simpa [Left] using hs'
      have h2:((s:ℂ)+I)∉Left:=by simpa [Left] using hs'
      rw [show F ((s:ℂ)+I)=B (q ((s:ℂ)+I)) by simp [F,h2],show F s=B (q s) by simp [F,h1]]
      simpa [q] using Bl (2*s-1) ⟨by linarith,by linarith [hs.2]⟩

/-- The actual composition of the first n time maps, in chronological order. -/
def totalMotion (M:ℕ→Motion)(s:ℕ→ℂ): ℕ → (ℂ ≃ₜ ℂ)
  | 0 => Homeomorph.refl ℂ
  | n+1 => (totalMotion M s n).trans ((M n).H (s n))

noncomputable def loopFactor:ℝ:=GeneralMultibrot.ActualMotionCircularStrip.C₀+1
lemma loopFactor_ge:1≤loopFactor:=by unfold loopFactor;linarith [GeneralMultibrot.ActualMotionCircularStrip.C₀_nonneg]

/-- Finite actual chronological motion chain; same entire marked physical
class and universal geometric cost, with no assumed QC conclusion. -/
theorem actual_motion_chain_short_loop (M:ℕ→Motion)(s:ℕ→ℂ)(hs:∀n,‖s n‖≤1/2)
    {Y:Set ℂ}(hY:IsOpen Y)(hYc:IsConnected Y)(hYn:Yᶜ.Nontrivial)
    {γ:ℝ→ℂ}(hγ:PwSmooth γ)(hγ0:γ 0=γ 1)(hγm:MapsTo γ (Icc 0 1) Y)
    {L:ℝ}(hL:0≤L)(hLen:len Y γ≤ENNReal.ofReal L):∀ N:ℕ,
    ∃ β:ℝ→ℂ,PwSmooth β∧β 0=β 1∧MapsTo β (Icc 0 1) (totalMotion M s N '' Y)∧
      FreeHtpy (totalMotion M s N '' Y) (fun t=>totalMotion M s N (γ t)) β∧
      len (totalMotion M s N '' Y) β≤ENNReal.ofReal (loopFactor^N*(1+L)-1):=by
  intro N
  induction N with
  | zero=>
    have hEq:totalMotion M s 0=Homeomorph.refl ℂ:=rfl
    have hcost:loopFactor^0*(1+L)-1=L:=by ring
    simpa [hEq,hcost] using
      (show ∃β,PwSmooth β∧β 0=β 1∧MapsTo β (Icc 0 1) Y∧FreeHtpy Y γ β∧len Y β≤ENNReal.ofReal L from
        ⟨γ,hγ,hγ0,hγm,free_refl hγ.1 hγm hγ0,hLen⟩)
  | succ n ih=>
    obtain ⟨β,hβ,hβ0,hβm,hβH,hβL⟩:=ih
    let H:=totalMotion M s n
    let Y':=H '' Y
    have hY':IsOpen Y':=H.isOpenMap _ hY
    have hYc':IsConnected Y':=hYc.image _ H.continuous.continuousOn
    have hYn':Y'ᶜ.Nontrivial:=by
      rw [show Y'ᶜ=H '' Yᶜ by rw [image_compl_eq H.bijective]]
      exact hYn.image H.injective
    have hA0:0≤loopFactor^n*(1+L)-1:=by
      have hpow:1≤loopFactor^n:=one_le_pow₀ loopFactor_ge
      nlinarith
    obtain ⟨η,hη,hη0,hηm,hηH,hηL⟩:=actual_one_motion_short_loop (M n) (hs n) hY' hYc' hYn' hβ hβ0 hβm hA0 hβL
    have hEq:totalMotion M s (n+1) '' Y=(M n).H (s n) '' Y':=by
      change (fun x=>(M n).H (s n) (H x)) '' Y=(M n).H (s n) '' (H '' Y)
      rw [image_image]
    rw [hEq]
    refine ⟨η,hη,hη0,hηm,?_,hηL.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact free_trans (free_map hβH ((M n).H (s n)).continuous (fun _ hz=>mem_image_of_mem _ hz)) hηH
    · unfold loopFactor at hA0 ⊢
      have hpow:1≤(GeneralMultibrot.ActualMotionCircularStrip.C₀+1)^n:=one_le_pow₀ (by linarith [GeneralMultibrot.ActualMotionCircularStrip.C₀_nonneg])
      rw [pow_succ]
      nlinarith [hA0]

end GeneralMultibrot.ActualContainLoopMotion

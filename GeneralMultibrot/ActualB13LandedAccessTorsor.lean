/- Proper paths to the SAME single terminal puncture form a
torsor under full based loop classes, with all early winding
retained. If two maps agree on every full based loop and one
proper reference access, they agree on the desired proper
access. No metric bound is transferred across this comparison. -/
module
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
public import GeneralMultibrot.ActualB13FiniteAvoidingTerminalPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_landed_split_access {O:Set ℂ}{p q:ℂ}{g:ℝ→ℂ}
    (G:LandedPath O p q g){u:ℝ}(hu:0<u)(hu1:u<1):
    let f:=fun t:ℝ=>g (u*t)
    let h:=fun t:ℝ=>g (u+(1-u)*t)
    FullPath O p (g u) f∧LandedPath O (g u) q h∧
      Lnd O g (ActualB13LandedPathClass.join f h):=by
  intro f h
  have hfM:MapsTo (fun t:ℝ=>u*t) I₁ I₀:=by
    intro t ht
    exact ⟨mul_nonneg hu.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hu.le).trans_lt (by simpa only[mul_one] using hu1)⟩
  have hhM:MapsTo (fun t:ℝ=>u+(1-u)*t) I₁ I₁:=by
    intro t ht
    exact ⟨add_nonneg hu.le (mul_nonneg (sub_nonneg.2 hu1.le) ht.1),by nlinarith[mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.2 hu1.le)]⟩
  have hhM₀:MapsTo (fun t:ℝ=>u+(1-u)*t) I₀ I₀:=by
    intro t ht
    exact ⟨add_nonneg hu.le (mul_nonneg (sub_nonneg.2 hu1.le) ht.1),by nlinarith[mul_lt_mul_of_pos_left ht.2 (sub_pos.2 hu1)]⟩
  let ρ:=fun t:ℝ=>2*u*t+(2-4*u)*max 0 (t-1/2)
  have hρa(t:ℝ)(ht:t≤1/2):ρ t=2*u*t:=by
    dsimp[ρ]
    rw[max_eq_left (show t-1/2≤0 by linarith),mul_zero,add_zero]
  have hρb(t:ℝ)(ht:1/2≤t):ρ t=u+(1-u)*(2*t-1):=by
    simp only[ρ,max_eq_right (by linarith : 0≤t-1/2)]
    ring
  have hρM:MapsTo ρ I₁ I₁:=by
    intro t ht
    by_cases he:t≤1/2
    · rw[hρa _ he,show 2*u*t=u*(2*t) by ring]
      exact landed_sub (hfM ⟨by linarith[ht.1],by linarith⟩)
    · rw[hρb _ (le_of_not_ge he)]
      exact hhM ⟨by linarith,by linarith[ht.2]⟩
  have hρM₀:MapsTo ρ I₀ I₀:=by
    intro t ht
    by_cases he:t≤1/2
    · rw[hρa _ he,show 2*u*t=u*(2*t) by ring]
      exact hfM ⟨by linarith[ht.1],by linarith⟩
    · rw[hρb _ (le_of_not_ge he)]
      exact hhM₀ ⟨by linarith,by linarith[ht.2]⟩
  have hρc:Continuous ρ:=by dsimp[ρ];fun_prop
  have hρ0:ρ 0=0:=by rw[hρa _ (by norm_num)];ring
  have hρ1:ρ 1=1:=by rw[hρb _ (by norm_num)];ring
  refine ⟨⟨G.1.comp (by fun_prop) (fun t ht=>landed_sub (hfM ht)),G.2.1.comp hfM,
      by simp[f,G.2.2.1],by simp[f]⟩,
    ⟨G.1.comp (by fun_prop) hhM,G.2.1.comp hhM₀,by simp[h],by simp[h,G.2.2.2]⟩,?_⟩
  have E:=Lnd.reparam G.1 G.2.1 continuousOn_id hρc.continuousOn (mapsTo_id _) hρM
    (mapsTo_id _) hρM₀ hρ0.symm hρ1.symm
  refine E.congr (fun _ _=>rfl) ?_
  intro t ht
  change g (ρ t)=ActualB13LandedPathClass.join f h t
  by_cases he:t≤1/2
  · rw[hρa _ he]
    simp only[ActualB13LandedPathClass.join,if_pos he,f]
    congr 1
    ring
  · rw[hρb _ (le_of_not_ge he)]
    simp only[ActualB13LandedPathClass.join,if_neg he,h]

/-- Full difference loop for two proper accesses, assuming their
actual short terminal pieces have been compared in the common
one-puncture region. -/
theorem actual_landed_access_loop_torsor {O:Set ℂ}{p a b q:ℂ}
    {g h r s c u v:ℝ→ℂ}
    (R:FullPath O p a r)(S:FullPath O p b s)(C:FullPath O a b c)
    (U:LandedPath O a q u)(V:LandedPath O b q v)
    (hG:Lnd O g (ActualB13LandedPathClass.join r u))(hH:Lnd O h (ActualB13LandedPathClass.join s v))
    (hTail:Lnd O u (ActualB13LandedPathClass.join c v)):
    let L:=ActualB13LandedPathClass.join (ActualB13LandedPathClass.join r c) (reversePath s)
    FullPath O p p L∧Lnd O g (ActualB13LandedPathClass.join L h):=by
  intro L
  let A:=ActualB13LandedPathClass.join r c
  have PA:=R.cat C
  have PL:FullPath O p p L:=PA.cat S.reverse
  have h1:=hG.trans (R.refl_class.cat hTail (R.2.2.2.trans U.2.2.1.symm))
  have h2:=actual_landed_concat_assoc R C V
  have h3:=PL.refl_class.cat hH (PL.2.2.2.trans (hH.ends.1.trans ((join_zero _ _).trans S.2.2.1)).symm)
  have hSV:=(S.refl_class.cat (Lnd.refl V.1 V.2.1) (S.2.2.2.trans V.2.2.1.symm)).left_path
  have SV:LandedPath O p q (ActualB13LandedPathClass.join s v):=⟨hSV.1,hSV.2.1,
    (join_zero _ _).trans S.2.2.1,(join_one _ _).trans V.2.2.2⟩
  have h4:=actual_landed_concat_assoc PA S.reverse SV
  have h5:=actual_reference_arm_cancel S.reverse V
  have hInv:reversePath (reversePath s)=s:=by funext t;simp[reversePath]
  rw[hInv] at h5
  have h6:=PA.refl_class.cat h5 (PA.2.2.2.trans ((join_zero _ _).trans S.reverse.2.2.1).symm)
  exact ⟨PL,h1.trans (h2.symm.trans ((h3.trans (h4.trans h6)).symm))⟩


/-- A true small terminal punctured ball suffices to construct
the full source difference loop for any two proper accesses to
that mark. No hidden assumption on the earlier path classes. -/
theorem actual_landed_access_difference_loop {O:Set ℂ}{p q:ℂ}
    {g h:ℝ→ℂ}(G:LandedPath O p q g)(H:LandedPath O p q h)(hq:q∉O)
    {ε:ℝ}(hε:0<ε)(hB:ball q ε\{q}⊆O):
    ∃L:ℝ→ℂ,FullPath O p p L∧Lnd O g (ActualB13LandedPathClass.join L h):=by
  obtain ⟨δ,hδ,hNG⟩:=Metric.continuousWithinAt_iff.1 (G.1 1 oI) ε hε
  obtain ⟨η,hη,hNH⟩:=Metric.continuousWithinAt_iff.1 (H.1 1 oI) ε hε
  let t₀:=1-min (δ/2) (min (η/2) (1/2))
  have ht₀:0<t₀:=by
    have hmin : min (δ/2) (min (η/2) (1/2)) ≤ (1/2:ℝ) :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [t₀]
    linarith
  have ht₁:t₀<1:=by
    have hmin : 0 < min (δ/2) (min (η/2) (1/2)) :=
      lt_min (half_pos hδ) (lt_min (half_pos hη) (show (0:ℝ)<1/2 by norm_num))
    dsimp [t₀]
    linarith
  have hGball(t:ℝ)(ht:t∈Icc t₀ 1):g t∈ball q ε:=by
    have hDist:dist t 1<δ:=by
      rw[Real.dist_eq,abs_of_nonpos (sub_nonpos.2 ht.2)]
      have hM:=min_le_left (δ/2) (min (η/2) (1/2))
      dsimp[t₀] at ht
      linarith[ht.1]
    have h:=hNG ⟨ht₀.le.trans ht.1,ht.2⟩ hDist
    rwa[G.2.2.2] at h
  have hHball(t:ℝ)(ht:t∈Icc t₀ 1):h t∈ball q ε:=by
    have hDist:dist t 1<η:=by
      rw[Real.dist_eq,abs_of_nonpos (sub_nonpos.2 ht.2)]
      have hM: min (δ/2) (min (η/2) (1/2))≤η/2:=
        (min_le_right _ _).trans (min_le_left _ _)
      dsimp[t₀] at ht
      linarith[ht.1]
    have h:=hNH ⟨ht₀.le.trans ht.1,ht.2⟩ hDist
    rwa[H.2.2.2] at h
  let B:=ball q ε\{q}
  let r:=fun t=>g (t₀*t)
  let s:=fun t=>h (t₀*t)
  let u:=fun t=>g (t₀+(1-t₀)*t)
  let v:=fun t=>h (t₀+(1-t₀)*t)
  obtain ⟨R,U,hGs⟩:=actual_landed_split_access G ht₀ ht₁
  obtain ⟨S,V,hHs⟩:=actual_landed_split_access H ht₀ ht₁
  have hgu:g t₀∈B:=⟨hGball _ ⟨le_rfl,ht₁.le⟩,
    fun he=>hq ((mem_singleton_iff.1 he) ▸ G.2.1 ⟨ht₀.le,ht₁⟩)⟩
  have hhu:h t₀∈B:=⟨hHball _ ⟨le_rfl,ht₁.le⟩,
    fun he=>hq ((mem_singleton_iff.1 he) ▸ H.2.1 ⟨ht₀.le,ht₁⟩)⟩
  have hMap(t:ℝ)(ht:t∈I₀):t₀+(1-t₀)*t∈Icc t₀ 1:=by
    exact ⟨by nlinarith[mul_nonneg (sub_nonneg.2 ht₁.le) ht.1],
      by nlinarith[mul_le_mul_of_nonneg_left ht.2.le (sub_nonneg.2 ht₁.le)]⟩
  have UB:LandedPath B (g t₀) q u:=⟨U.1,
    fun t ht=>⟨hGball _ (hMap _ ht),fun he=>hq ((mem_singleton_iff.1 he) ▸ U.2.1 ht)⟩,U.2.2⟩
  have VB:LandedPath B (h t₀) q v:=⟨V.1,
    fun t ht=>⟨hHball _ (hMap _ ht),fun he=>hq ((mem_singleton_iff.1 he) ▸ V.2.1 ht)⟩,V.2.2⟩
  obtain ⟨c,hc,_⟩:=actual_open_finite_avoiding_terminal_path (U:=ball q ε)
    isOpen_ball (convex_ball q ε).isPreconnected (Set.finite_singleton q)
    hgu hhu.1
  have CB:FullPath B (g t₀) (h t₀) c:=by
    refine ⟨hc.1,?_,hc.2.2⟩
    intro t ht
    by_cases he:t=1
    · rwa[he,hc.2.2.2]
    · exact hc.2.1 ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
  have hCV:=(CB.refl_class.cat (Lnd.refl VB.1 VB.2.1) (CB.2.2.2.trans VB.2.2.1.symm)).left_path
  have CV:LandedPath B (g t₀) q (ActualB13LandedPathClass.join c v):=⟨hCV.1,hCV.2.1,
    (join_zero _ _).trans CB.2.2.1,(join_one _ _).trans VB.2.2.2⟩
  let Ψ:ℂ→ℂ:=fun z=>z-q
  let Φ:ℂ→ℂ:=fun z=>q+z
  have hΨ:MapsTo Ψ B (ball (0:ℂ) ε\{0}):=by
    intro z hz
    refine ⟨?_,?_⟩
    · simpa[Ψ,mem_ball,dist_eq_norm] using hz.1
    · intro he
      exact hz.2 (mem_singleton_iff.2 (sub_eq_zero.1 (mem_singleton_iff.1 he)))
  have hΦ:MapsTo Φ (ball (0:ℂ) ε\{0}) B:=by
    intro z hz
    refine ⟨?_,?_⟩
    · simpa[Φ,mem_ball,dist_eq_norm] using hz.1
    · intro he
      exact hz.2 (mem_singleton_iff.2 (by have e:=mem_singleton_iff.1 he;dsimp[Φ] at e;linear_combination e))
  have hLift{a:ℂ}{w:ℝ→ℂ}(W:LandedPath B a q w):
      LandedPath (ball (0:ℂ) ε\{0}) (Ψ a) 0 (Ψ ∘ w):=
    ⟨(show Continuous Ψ by dsimp[Ψ];fun_prop).comp_continuousOn W.1,
      hΨ.comp W.2.1,congrArg Ψ W.2.2.1,by simp[Ψ,W.2.2.2]⟩
  have hLocal:=actual_sole_puncture_convex_class (convex_ball (0:ℂ) ε)
    (mem_ball_self hε) (hLift UB) (hLift CV)
  have hLocal':Lnd B u (ActualB13LandedPathClass.join c v):=
    (hLocal.compOn (show Continuous Φ by dsimp[Φ];fun_prop).continuousOn
      (subset_univ _) (mem_univ _) hΦ).congr (fun t ht=>by simp[Φ,Ψ])
      (fun t ht=>by simp[Φ,Ψ])
  have C:FullPath O (g t₀) (h t₀) c:=⟨CB.1,CB.2.1.mono_right hB,CB.2.2⟩
  exact ⟨ActualB13LandedPathClass.join (ActualB13LandedPathClass.join r c) (reversePath s),
    actual_landed_access_loop_torsor R S C U V hGs hHs (hLocal'.mono hB)⟩


/-- Once Ψ and F agree on all full based loops and one reference
proper access, their images of the desired true access agree.
The particular source difference loop remains explicit so the
conclusion can use an actual induced π₁ equality. -/
theorem actual_landed_access_transport_from_loop_agreement
    {O O':Set ℂ}{F J:ℂ→ℂ}(hFc:Continuous F)(hJc:Continuous J)
    (hFM:MapsTo F O O')(hJM:MapsTo J O O')
    {p q:ℂ}{g h L:ℝ→ℂ}
    (G:LandedPath O p q g)(H:LandedPath O p q h)
    (P:FullPath O p p L)
    (hClass:Lnd O g (ActualB13LandedPathClass.join L h))
    (hLoop:Lnd O' (F ∘ L) (J ∘ L))
    (hRef:Lnd O' (F ∘ h) (J ∘ h)):
    Lnd O' (F ∘ g) (J ∘ g):=by
  have hF:=hClass.compOn hFc.continuousOn (subset_univ _) (mem_univ _) hFM
  have hJ:=hClass.compOn hJc.continuousOn (subset_univ _) (mem_univ _) hJM
  have hJoin (K : ℂ → ℂ) :
      K ∘ ActualB13LandedPathClass.join L h =
        ActualB13LandedPathClass.join (K ∘ L) (K ∘ h) := by
    funext t
    by_cases e:t≤1/2
    · simp only [Function.comp_apply,ActualB13LandedPathClass.join,if_pos e]
    · simp only [Function.comp_apply,ActualB13LandedPathClass.join,if_neg e]
  rw [hJoin] at hF hJ
  have hE:(F ∘ L) 1=(F ∘ h) 0:=congrArg F (P.2.2.2.trans H.2.2.1.symm)
  exact hF.trans ((hLoop.cat hRef hE).trans hJ.symm)

end GeneralMultibrot.ActualNormalizedFilledEnd

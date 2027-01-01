/- A proper fixed-end landed square can forget winding only at
its terminal puncture. Truncate the entire square uniformly in
one actual marked disk. The resulting discrepancy is a literal
single terminal peripheral loop, never a multipuncture winding
vector. -/
module
public import GeneralMultibrot.ActualB13MovingBaseLandedArcClass
public import GeneralMultibrot.ActualB13ReferenceArmTransport
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4500000

private theorem reverse_reverse_eq (f:ℝ→ℂ):reversePath (reversePath f)=f:=by
  funext t;dsimp[reversePath];congr 1;ring

private theorem full_mono {O V:Set ℂ}{a b:ℂ}{f:ℝ→ℂ}
    (F:FullPath O a b f)(h:O⊆V):FullPath V a b f:=
  ⟨F.1,F.2.1.mono_right h,F.2.2⟩

/-- Right cancellation obtained by reversing the existing exact
reference-arm cancellation theorem. -/
theorem actual_PcEx_full_right_backtrack {O:Set ℂ}{a b c:ℂ}{f g:ℝ→ℂ}
    (F:FullPath O a b f)(G:FullPath O b c g):
    Lnd O (join (join f g) (reversePath g)) f:=by
  have h:=actual_reference_arm_cancel G F.reverse.asLanded
  have hEnd:join g (join (reversePath g) (reversePath f)) 1∈O:=by
    rw[join_one,join_one,reversePath,sub_self,F.2.2.1]
    exact F.2.2.1 ▸ F.2.1 zI
  have hR:=h.reverse hEnd
  rw[actual_reverse_join_eq (by rw[join_zero];exact G.2.2.2.trans G.reverse.2.2.1.symm),
    actual_reverse_join_eq (G.reverse.2.2.2.trans F.reverse.2.2.1.symm)] at hR
  simpa only[reverse_reverse_eq] using hR

/-- Uniform terminal cut of the actual landed square. -/
theorem actual_PcEx_uniform_landed_terminal_cut {O U:Set ℂ}{H:ℝ×ℝ→ℂ}{a:ℂ}
    (hH:ContinuousOn H (I₁×ˢI₁))(hU:IsOpen U)(ha:a∈U)
    (hEnd:∀s∈I₁,H (s,1)=a):
    ∃t₀:ℝ,1/2<t₀∧t₀<1∧∀s∈I₁,H (s,t₀)∈U:=by
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.1 hU a ha
  obtain ⟨δ,hδ,hCont⟩:=Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH) ε hε
  let t₀:ℝ:=1-min (δ/2) (1/4)
  have ht₀:1/2<t₀:=by dsimp[t₀];linarith[min_le_right (δ/2) (1/4:ℝ)]
  have ht₁:t₀<1:=by dsimp[t₀];linarith[lt_min (half_pos hδ) (show (0:ℝ)<1/4 by norm_num)]
  have hDist:1-t₀<δ:=by dsimp[t₀];linarith[min_le_left (δ/2) (1/4:ℝ)]
  refine ⟨t₀,ht₀,ht₁,?_⟩
  intro s hs
  have hst:(s,t₀)∈I₁×ˢI₁:=⟨hs,by constructor <;> linarith⟩
  have hso:(s,(1:ℝ))∈I₁×ˢI₁:=⟨hs,oI⟩
  have hd:dist (s,t₀) (s,1)<δ:=by
    rw[Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonpos (by linarith),neg_sub,max_eq_right (by linarith)]
    exact hDist
  have hh:=hCont (s,t₀) hst (s,1) hso hd
  rw[hEnd s hs] at hh
  exact hBall hh

/-- Exact peripheral correction for a common landed final arm.
V is the actual punctured terminal disk (possibly including its
rim), U a smaller open neighborhood of the landing point. -/
theorem actual_PcEx_landed_suffix_peripheral {O U V:Set ℂ}{p m a:ℂ}{f g r:ℝ→ℂ}
    (F:FullPath O p m f)(G:FullPath O p m g)
    (R:LandedPath V m a r)(hVO:V⊆O)
    (hU:IsOpen U)(ha:a∈U)(hUV:U∩O⊆V)
    (hClass:Lnd O (join f r) (join g r)):
    ∃l:ℝ→ℂ,FullPath V m m l∧Lnd O f (join g l):=by
  obtain ⟨H,hHc,hHm,hHe,hHf⟩:=hClass
  have hEnd:∀s∈I₁,H (s,1)=a:=by
    intro s hs;rw[(hHf _ hs).2,join_one,R.2.2.2]
  obtain ⟨t₀,ht₀,ht₁,hTail⟩:=actual_PcEx_uniform_landed_terminal_cut (O:=O) hHc hU ha hEnd
  let k:=2*t₀-1
  have hk:0<k:=by dsimp[k];linarith
  have hk1:k<1:=by dsimp[k];linarith
  let stub:ℝ→ℂ:=fun t=>r (k*t)
  let m₀:=r k
  have hStub:FullPath V m m₀ stub:=by
    have hMap:MapsTo (fun t:ℝ=>k*t) I₁ I₀:=fun t ht=>
      ⟨mul_nonneg hk.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hk.le).trans_lt (by simpa using hk1)⟩
    exact ⟨R.1.comp (continuous_const.mul continuous_id).continuousOn (hMap.mono_right landed_sub),
      R.2.1.comp hMap,by simp[stub,R.2.2.1],by simp[stub,m₀]⟩
  let seam:ℝ→ℂ:=fun s=>H (s,t₀)
  have ht0I:t₀∈I₀:=⟨by linarith,ht₁⟩
  have hSeam:FullPath V m₀ m₀ seam:=by
    refine ⟨hHc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs=>⟨hs,landed_sub ht0I⟩),fun s hs=>hUV ⟨hTail s hs,hHm ⟨hs,ht0I⟩⟩,?_,?_⟩
    · dsimp[seam];rw[(hHe _ (landed_sub ht0I)).1,join,if_neg (not_le.2 ht₀)]
    · dsimp[seam];rw[(hHe _ (landed_sub ht0I)).2,join,if_neg (not_le.2 ht₀)]
  let θ:ℝ→ℝ:=fun t=>min t (1/2)+k*max 0 (t-1/2)
  have hθc:Continuous θ:=by dsimp[θ];fun_prop
  have hθL(t:ℝ)(ht:t≤1/2):θ t=t:=by dsimp[θ];rw[min_eq_left ht,max_eq_left (by linarith),mul_zero,add_zero]
  have hθR(t:ℝ)(ht:1/2≤t):θ t=1/2+k*(t-1/2):=by
    dsimp[θ];rw[min_eq_right ht,max_eq_right (by linarith)]
  have hθ:MapsTo θ I₁ I₀:=by
    intro t ht
    by_cases e:t≤1/2
    · rw[hθL t e];exact ⟨ht.1, e.trans_lt (by norm_num)⟩
    · rw[hθR t (le_of_not_ge e)]
      have h:=mul_le_mul_of_nonneg_left (show t-1/2≤1/2 by linarith[ht.2]) hk.le
      exact ⟨by nlinarith[mul_nonneg hk.le (show 0≤t-1/2 by linarith)],by nlinarith⟩
  have hθ0:θ 0=0:=hθL 0 (by norm_num)
  have hθ1:θ 1=t₀:=by rw[hθR 1 (by norm_num)];dsimp[k];ring
  let K:ℝ×ℝ→ℂ:=fun z=>H (z.1,θ z.2)
  have hKc:ContinuousOn K (I₁×ˢI₁):=hHc.comp
    (continuous_fst.prodMk (hθc.comp continuous_snd)).continuousOn
    (fun z hz=>⟨hz.1,landed_sub (hθ hz.2)⟩)
  have hKm:MapsTo K (I₁×ˢI₁) O:=fun z hz=>hHm ⟨hz.1,hθ hz.2⟩
  have hK0(s:ℝ)(hs:s∈I₁):K (s,0)=p:=by
    dsimp[K];rw[hθ0,(hHf s hs).1,join_zero,F.2.2.1]
  have hK1(s:ℝ):K (s,1)=seam s:=by dsimp[K,seam];rw[hθ1]
  have hCut(f':ℝ→ℂ)(t:ℝ)(ht:t∈I₁):
      join f' r (θ t)=join f' stub t:=by
    by_cases e:t≤1/2
    · simp only[hθL t e,join,if_pos e]
    · rw[hθR t (le_of_not_ge e)]
      have hn:¬1/2+k*(t-1/2)≤1/2:=not_le_of_gt (by nlinarith[mul_pos hk (sub_pos.2 (not_le.1 e))])
      simp only[join,if_neg hn,if_neg e]
      dsimp[stub];congr 1;ring
  have hKEnds(t:ℝ)(ht:t∈I₁):K (0,t)=join f stub t∧K (1,t)=join g stub t:=by
    dsimp[K]
    exact ⟨((hHe _ (landed_sub (hθ ht))).1).trans (hCut f t ht),
      ((hHe _ (landed_sub (hθ ht))).2).trans (hCut g t ht)⟩
  have hMob:=actual_moving_base_landed_arc_class (O:=O) (a:=1) one_pos hKc
    (hKm.mono_left (prod_mono_right Ioc_subset_Icc_self)) hK0
  dsimp at hMob
  have hRev:Lnd O (reversePath (join f stub)) (join seam (reversePath (join g stub))):=by
    apply hMob.congr
    · intro t ht
      simpa only[one_mul,reversePath] using (hKEnds (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩).1
    · intro t ht
      by_cases h:t≤1/2
      · simp only[join,if_pos h,reversePath,one_mul]
        exact hK1 _
      · simp only[join,if_neg h,reversePath,one_mul]
        exact (hKEnds (1-(2*t-1)) ⟨by linarith[ht.2],by linarith⟩).2
  have hBase:p∈O:=F.2.2.1 ▸ F.2.1 zI
  have hR:=hRev.reverse (by simpa [reversePath,join_zero,F.2.2.1] using hBase)
  rw[reverse_reverse_eq,actual_reverse_join_eq (by rw[reversePath,sub_zero,join_one,hSeam.2.2.2,hStub.2.2.2]),
    reverse_reverse_eq] at hR
  have R':FullPath O m m₀ stub:=full_mono hStub hVO
  have S':FullPath O m₀ m₀ seam:=full_mono hSeam hVO
  let l:=join stub (join (reversePath seam) (reversePath stub))
  have hl:FullPath V m m l:=hStub.cat (hSeam.reverse.cat hStub.reverse)
  have hEq:=hR.cat R'.reverse.refl_class
    (by rw[join_one,R'.2.2.2,R'.reverse.2.2.1])
  have hA:=actual_landed_concat_assoc (G.cat R') S'.reverse R'.reverse.asLanded
  have hB:=actual_landed_concat_assoc G R' (S'.reverse.cat R'.reverse).asLanded
  exact ⟨l,hl,(actual_PcEx_full_right_backtrack F R').symm.trans (hEq.trans (hA.trans hB))⟩

end GeneralMultibrot.ActualB14PieceQc

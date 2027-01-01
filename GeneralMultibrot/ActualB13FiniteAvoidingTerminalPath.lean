/- Existence of one genuine physical terminal path within an
ACTUAL open connected neighborhood, avoiding all finite inverse
punctures until its landing. The last segment is chosen in the
physical open ball missing all other punctures. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_open_finite_avoiding_terminal_path {U P:Set ℂ}
    (hU:IsOpen U)(hUc:IsPreconnected U)(hP:P.Finite){a b:ℂ}
    (ha:a∈U\P)(hb:b∈U):
    ∃g:ℝ→ℂ,LandedPath (U\P) a b g∧MapsTo g I₁ U:=by
  have hPo:IsOpen (U\(P\{b})):=hU.sdiff (hP.subset sdiff_subset).isClosed
  have hbO:b∈U\(P\{b}):=⟨hb,fun h=>h.2 (mem_singleton b)⟩
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.1 hPo b hbO
  let w:ℂ:=b+((ε/2:ℝ):ℂ)
  have hwB:w∈ball b ε:=by
    rw[mem_ball,dist_eq_norm,show w-b=((ε/2:ℝ):ℂ) by dsimp[w];ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    linarith
  have hwb:w≠b:=by
    intro e
    have he:((ε/2:ℝ):ℂ)=0:=by dsimp[w] at e;linear_combination e
    have hRe:=congrArg Complex.re he
    simp at hRe
    linarith
  have hw: w∈U\P:=by
    refine ⟨(hBall hwB).1,?_⟩
    intro he
    exact (hBall hwB).2 ⟨he,fun h=>hwb (mem_singleton_iff.1 h)⟩
  have hPc:IsPreconnected (U\P):=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
      (by simp[Complex.rank_real_complex]) hU hUc hP.isClosed hP.isDiscrete
  have hPath:IsPathConnected (U\P):=(hU.sdiff hP.isClosed).isConnected_iff_isPathConnected.1 ⟨⟨a,ha⟩,hPc⟩
  obtain ⟨γ,hγ⟩:=hPath.joinedIn a ha w hw
  let l:=fun t:ℝ=>(1-t) • w+t • b
  have hlC:Continuous l:=by dsimp[l];fun_prop
  have hlM:MapsTo l I₁ (ball b ε):=by
    intro t ht
    exact (convex_ball b ε) hwB (mem_ball_self hε) (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hl₀:l 0=w:=by simp[l]
  have hl₁:l 1=b:=by simp[l]
  have hlA:MapsTo l I₀ (U\P):=by
    intro t ht
    have hB:=hBall (hlM (landed_sub ht))
    refine ⟨hB.1,?_⟩
    intro h
    apply hB.2
    refine ⟨h,?_⟩
    intro hEq
    have H:l t=b:=mem_singleton_iff.1 hEq
    have e:(1-t) • (w-b)=0:=by
      calc
        (1-t) • (w-b)=l t-b:=by dsimp[l];push_cast;ring
        _=0:=by rw[H,sub_self]
    exact smul_ne_zero (sub_pos.2 ht.2).ne' (sub_ne_zero.2 hwb) e
  have hγC:Continuous γ.extend:=γ.continuous_extend
  have hγM:MapsTo γ.extend I₁ (U\P):=fun t ht=>by rw[Path.extend_apply γ ht];exact hγ ⟨t,ht⟩
  have hγ0:γ.extend 0=a:=by simp
  have hγ1:γ.extend 1=w:=by simp
  let g:=ActualB13LandedPathClass.join γ.extend l
  refine ⟨g,⟨join_continuous hγC.continuousOn hlC.continuousOn (hγ1.trans hl₀.symm),?_,?_,?_⟩,?_⟩
  · intro t ht
    dsimp[g,ActualB13LandedPathClass.join]
    split_ifs with h
    · exact hγM ⟨by linarith[ht.1],by linarith⟩
    · exact hlA ⟨by linarith,by linarith[ht.2]⟩
  · exact (join_zero _ _).trans hγ0
  · exact (join_one _ _).trans hl₁
  · intro t ht
    dsimp[g,ActualB13LandedPathClass.join]
    split_ifs with h
    · exact (hγM ⟨by linarith[ht.1],by linarith⟩).1
    · exact (hBall (hlM ⟨by linarith,by linarith[ht.2]⟩)).1

/-- Simultaneous forward safety in the prescribed finite list
of actual open physical neighborhoods. The common connected
petal Q, including its true divider a and critical value c,
ensures that all these simultaneous constraints have one
actual connected open component. No path inside a possibly
nonlocally connected petal is assumed. -/
theorem actual_simultaneous_horizon_terminal_connector {d N:ℕ}(hd:2≤d)
    {c a:ℂ}(hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] a)=(criticalIter d c)^[m] a)
    {Q:Set ℂ}(hQ:IsPreconnected Q)(ha:a∈Q)(hcQ:criticalOrbit d c 1∈Q)
    (W:Fin N→Set ℂ)(hW:∀i,IsOpen (W i))
    (hQW:∀i:Fin N,MapsTo ((criticalIter d c)^[i.val]) Q (W i)):
    ∃g:ℝ→ℂ,LandedPath (horizonPunctures d c N)ᶜ a (criticalOrbit d c 1) g∧
      ∀i:Fin N,MapsTo ((criticalIter d c)^[i.val]∘g) I₁ (W i):=by
  let U:=⋂i:Fin N,((criticalIter d c)^[i.val]) ⁻¹' W i
  have hf:Continuous (criticalIter d c):=continuous_id.pow d |>.add continuous_const
  have hU:IsOpen U:=isOpen_iInter_of_finite fun i=>(hW i).preimage (hf.iterate _)
  have hQU:Q⊆U:=fun z hz=>mem_iInter.2 (fun i=>hQW i hz)
  let V:=connectedComponentIn U a
  have hV:IsOpen V:=hU.connectedComponentIn
  have hQV:Q⊆V:=hQ.subset_connectedComponentIn ha hQU
  have haV:a∈V:=hQV ha
  have hcV:criticalOrbit d c 1∈V:=hQV hcQ
  have haNo:a∉horizonPunctures d c N:=actual_preperiodic_avoids_finite_horizon hc hn hper
  obtain ⟨g,hg,hgV⟩:=actual_open_finite_avoiding_terminal_path hV isPreconnected_connectedComponentIn
    (horizonPunctures_finite hd c N) ⟨haV,haNo⟩ hcV
  refine ⟨g,⟨hg.1,fun t ht=>(hg.2.1 ht).2,hg.2.2.1,hg.2.2.2⟩,?_⟩
  intro i t ht
  exact mem_iInter.1 (connectedComponentIn_subset U a (hgV ht)) i

end GeneralMultibrot.ActualNormalizedFilledEnd

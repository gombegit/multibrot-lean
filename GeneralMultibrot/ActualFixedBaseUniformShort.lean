/- Compact families of actual paths avoiding a fixed closed obstacle
have uniformly short homotopic polygon representatives. Used for
the arbitrary, fixed physical center at the start of a satellite tail. -/
module
public import GeneralMultibrot.MotionPhysicalPolygon
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

/-- A uniform subdivision of a compact family, with positive physical
clearance from the obstacle, gives an honest bounded Short length. -/
theorem compact_family_uniform_short {X:Type*}[MetricSpace X][CompactSpace X][Nonempty X]
    {W:Set ℂ}(hW:IsClosed W)(hWne:W.Nonempty)
    (F:X×unitInterval→ℂ)(hF:Continuous F)(hAvoid:∀q,F q∉W):
    ∃K:ℝ,0≤K∧∀ x:X,∀{a b:ℂ}(γ:Path a b),(∀s,γ s=F (x,s))→Short Wᶜ (ed W) γ K:=by
  classical
  have hRne:(range F).Nonempty:=⟨F (Classical.choice ‹Nonempty X›,0),mem_range_self _⟩
  obtain ⟨z,hz,hmin⟩:∃ z∈range F,IsMinOn (fun w=>infDist w W) (range F) z:=
    (isCompact_range hF).exists_isMinOn hRne (continuous_infDist_pt W).continuousOn
  let δ:=infDist z W
  have hzW:z∉W:=by obtain ⟨q,rfl⟩:=hz;exact hAvoid q
  have hδ:0<δ:=(hW.notMem_iff_infDist_pos hWne).1 hzW
  have hclear:∀q:X×unitInterval,δ≤ infDist (F q) W:=fun q=>hmin (mem_range_self q)
  obtain ⟨ε,hε,hU⟩:=Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hF) (δ/2) (half_pos hδ)
  obtain ⟨k,hk⟩:=exists_nat_one_div_lt hε
  let N:=k+1
  have hN:0<N:=by unfold N;omega
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  have hTimeStep:1/(N:ℝ)<ε:=by simpa [N,Nat.cast_add] using hk
  let T:ℕ→ℝ:=fun i=>(i:ℝ)/(N:ℝ)
  have hT:Monotone T:=fun i j hij=>div_le_div_of_nonneg_right (by exact_mod_cast hij) hNR.le
  have hT0:T 0=0:=by simp [T]
  have hTN:T N=1:=by simp [T,hNR.ne']
  refine ⟨2*(N:ℝ),by positivity,?_⟩
  intro x a b γ hγ
  let c:ℕ→ℂ:=fun i=>γ.extend (T i)
  let r:ℕ→ℝ:=fun _=>δ/2
  have hTi:∀ i≤N,T i∈Icc (0:ℝ) 1:=by
    intro i hi
    exact ⟨hT0 ▸ hT (Nat.zero_le i),hTN ▸ hT hi⟩
  have hδc:∀ i<N,δ≤ infDist (c i) W:=by
    intro i hi
    have hi' := hTi i hi.le
    change δ≤ infDist (γ.extend (T i)) W
    rw [Path.extend_apply γ hi',hγ]
    exact hclear _
  have hBall:∀ i<N,ball (c i) (r i)⊆Wᶜ:=by
    intro i hi w hw hwW
    have hh:=infDist_le_dist_of_mem hwW (x:=c i)
    have hdist:dist (c i) w<δ/2:=by rw [dist_comm];exact hw
    linarith only [hh,hdist,hδc i hi,hδ]
  have hEd:∀ i<N,∀ w∈ball (c i) (r i),ed W w≤1/r i:=by
    intro i hi w hw
    have hh:=infDist_le_infDist_add_dist (s:=W) (x:=c i) (y:=w)
    have hd:dist (c i) w<δ/2:=by rw [dist_comm];exact hw
    have hwp:0< infDist w W:=(hW.notMem_iff_infDist_pos hWne).1 (hBall i hi hw)
    unfold ed r
    rw [inv_eq_one_div,div_le_div_iff₀ hwp (half_pos hδ)]
    linarith only [hh,hd,hδc i hi]
  have hγB:∀ i<N,∀ s∈Icc (T i) (T (i+1)),γ.extend s∈ball (c i) (r i):=by
    intro i hi s hs
    have hti:=hTi i hi.le
    have htj:=hTi (i+1) (by omega)
    have hs':s∈Icc (0:ℝ) 1:=⟨hti.1.trans hs.1,hs.2.trans htj.2⟩
    let v:unitInterval:=⟨s,hs'⟩
    let w:unitInterval:=⟨T i,hti⟩
    have hdist:dist (x,v) (x,w)<ε:=by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      change dist s (T i)<ε
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hs.1)]
      have hstep:T (i+1)-T i=1/(N:ℝ):=by
        dsimp [T]
        push_cast
        ring
      linarith only [hs.2,hstep,hTimeStep]
    change dist (γ.extend s) (γ.extend (T i))<δ/2
    rw [Path.extend_apply γ hs',Path.extend_apply γ hti,hγ,hγ]
    exact hU hdist
  have h:=short_of_balls γ hT hT0 hTN (M:=1) (by norm_num) hBall hEd hγB
  simpa only [mul_one] using h

end GeneralMultibrot.ActualMotionQuasisymmetry

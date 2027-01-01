/- Lower approximation of every actual Julia frontier point by nearby
connected-model filled sets. At a nonzero limit c, use the TWO
literal bounded orbit values 0 and c_j. If a disk omits the entire
nearby filled set, all actual iterates divided by c_j omit 0,1.
For EACH finite n pass Schottky's bound to the parameter limit,
uniformly in n. No repelling-point density, hyperbolicity density,
or filled-interior lower semicontinuity. SOURCE ONLY. -/
module
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.FilledJulia
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ElementarySchottkyConsequences
namespace GeneralMultibrot.ActualPrimitiveFrontierFilledLower
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_julia_frontier_lower_filled
    {ι:Type*}{l:Filter ι}[NeBot l]{d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c≠0){a:ι→ℂ}(ha:∀i,a i∈multibrotSet d)
    (hLim:Tendsto a l (𝓝 c))
    {z:ℂ}(hz:z∈frontier (filledJuliaSet d c)){r:ℝ}(hr:0<r):
    ∀ᶠ i in l,∃w∈filledJuliaSet d (a i),w∈ball z r:=by
  by_contra hn
  have hFreq:∃ᶠ i in l,∀w∈ball z r,w∉filledJuliaSet d (a i):=by
    apply (not_eventually.1 hn).mono
    intro i hi w hw hK
    exact hi ⟨w,hK,hw⟩
  let F(n:ℕ)(i:ι)(w:ℂ):ℂ:=(criticalIter d (a i))^[n] w/a i
  let G(n:ℕ)(w:ℂ):ℂ:=(criticalIter d c)^[n] w/c
  have hZ:z∈filledJuliaSet d c:=(isClosed_filledJuliaSet hd c).frontier_subset hz
  have hBound:∀n,‖G n z‖≤(1+‖c‖)/‖c‖:=by
    intro n
    change ‖(criticalIter d c)^[n] z/c‖≤_
    rw[norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    have hK:(criticalIter d c)^[n] z∈filledJuliaSet d c:=by
      -- Filled-orbit invariance from the literal Green equation.
      apply (mem_filledJuliaSet_iff_green hd).2
      rw[greenPotential_iterate d hd c z n,greenPotential_zero_of_mem_filled hd hZ,mul_zero]
    exact mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd c hK)
  let B:ℝ:=(1+‖c‖)/‖c‖+1
  obtain ⟨S,hSch⟩:=schottky.disk B
  have hQ:∀n w,Tendsto (fun i=>F n i w) l (𝓝 (G n w)):=by
    intro n w
    have hP:∀k:ℕ,Continuous (fun b:ℂ=>(criticalIter d b)^[k] w):=by
      intro k
      induction k with
      |zero=>simpa using continuous_const
      |succ k ih=>
        have he:(fun b:ℂ=>(criticalIter d b)^[k+1] w)=(fun b=>((criticalIter d b)^[k] w)^d+b):=
          funext fun b=>by rw[iterate_succ_apply'];rfl
        rw[he]
        exact (ih.pow d).add continuous_id
    exact (((hP n).tendsto c).comp hLim).div hLim hc
  have hBoundEvery(n:ℕ)(w:ℂ)(hw:w∈ball z (r/2)):‖G n w‖≤S:=by
    have hNear:∀ᶠ i in l,a i≠0∧‖F n i z‖<B:=
      (hLim.eventually_ne hc).and ((hQ n z).norm.eventually_mem
        (Iio_mem_nhds (by dsimp[B];linarith[hBound n])))
    have hBfreq:∃ᶠ i in l,‖F n i w‖≤S:=by
      apply (hFreq.and_eventually hNear).mono
      intro i hi
      obtain ⟨hNo,hi0,hiB⟩:=hi
      have hFd:DifferentiableOn ℂ (F n i) (ball z r):=
        ((differentiable_iterate d (a i) n).div_const _).differentiableOn
      have hOmit:∀v∈ball z r,F n i v≠0∧F n i v≠1:=by
        intro v hv
        have hOrbit:∀u:ℂ,u∈filledJuliaSet d (a i)→(criticalIter d (a i))^[n] v=u→
            v∈filledJuliaSet d (a i):=by
          intro u hu he
          apply (mem_filledJuliaSet_iff_green hd).2
          have hGreen:=greenPotential_zero_of_mem_filled hd hu
          rw[←he,greenPotential_iterate d hd (a i) v n] at hGreen
          exact (mul_eq_zero.1 hGreen).resolve_left (pow_ne_zero _ (by positivity))
        refine ⟨?_,?_⟩
        · intro he
          have h0:(criticalIter d (a i))^[n] v=0:=by
            have hE:((criticalIter d (a i))^[n] v)=0*a i:=(div_eq_iff hi0).1 he
            simpa using hE
          exact hNo v hv (hOrbit 0 ((mem_multibrotSet_iff_zero_mem_filled d (a i)).1 (ha i)) h0)
        · intro he
          have h1:(criticalIter d (a i))^[n] v=a i:=by
            have hE:((criticalIter d (a i))^[n] v)=1*a i:=(div_eq_iff hi0).1 he
            simpa using hE
          have hA:a i∈filledJuliaSet d (a i):=by
            apply (mem_filledJuliaSet_iff_green hd).2
            have hAt0 := greenPotential_step d hd (a i) (0:ℂ)
            rw [greenPotential_zero_of_mem hd (ha i),mul_zero] at hAt0
            simpa only [criticalIter,zero_pow (by omega:d≠0),zero_add] using hAt0
          exact hNo v hv (hOrbit (a i) hA h1)
      exact hSch (F n i) z r hr hFd hOmit hiB.le w hw
    by_contra! h
    have hLarge:∀ᶠ i in l,S<‖F n i w‖:=(hQ n w).norm.eventually_mem (Ioi_mem_nhds h)
    have hFalse:∃ᶠ i in l,False:=(hBfreq.and_eventually hLarge).mono fun i hi=>(not_lt_of_ge hi.1) hi.2
    simp at hFalse
  have hSub:ball z (r/2)⊆filledJuliaSet d c:=by
    intro w hw
    change Bornology.IsBounded (Set.range fun n:ℕ=>(criticalIter d c)^[n] w)
    apply isBounded_iff_forall_norm_le.2
    refine ⟨S*‖c‖,?_⟩
    rintro _ ⟨n,rfl⟩
    have he:=hBoundEvery n w hw
    change ‖(criticalIter d c)^[n] w/c‖≤S at he
    rw[norm_div] at he
    exact (div_le_iff₀ (norm_pos_iff.2 hc)).1 he
  exact hz.2 (mem_interior.2 ⟨ball z (r/2),hSub,isOpen_ball,mem_ball_self (half_pos hr)⟩)

end GeneralMultibrot.ActualPrimitiveFrontierFilledLower

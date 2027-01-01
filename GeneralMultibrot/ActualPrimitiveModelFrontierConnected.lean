/- The whole model Multibrot frontier is connected without MLC:
intersect the decreasing compact closures of the genuine full
external low-height annuli. No individual ray landing assumed. -/
module
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.ParameterPotentialTopology
public import GeneralMultibrot.TauCeti.Topology.Continuum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualPrimitiveModelFrontierConnected
set_option maxHeartbeats 4000000
set_option autoImplicit false

theorem actual_multibrot_frontier_preconnected {d:ℕ}(hd:2≤d):
    IsPreconnected (frontier (multibrotSet d)):=by
  obtain ⟨E,_,_⟩:=actual_exteriorData d hd
  let η:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have hη:∀n,0<η n:=by intro n;dsimp[η];positivity
  have hηlim:Tendsto η atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let A:ℕ→Set ℂ:=fun n=>{z|0<scaledPotential d z∧scaledPotential d z<η n}
  let K:ℕ→Set ℂ:=fun n=>closure (A n)
  have hImage(n:ℕ):A n=parameterStrip E '' (Ioo 0 (η n)×ˢ(univ:Set ℝ)):=by
    ext z;constructor
    · intro hz
      obtain ⟨q,hq,hqEq,hzEq⟩:=parameterStrip_onto hd E hz.1
      exact ⟨q,⟨⟨hq,by simpa only[hqEq] using hz.2⟩,mem_univ _⟩,hzEq⟩
    · rintro ⟨q,hq,rfl⟩
      have h:=parameterStrip_potential E hq.1.1
      change 0<scaledPotential d (parameterStrip E q)∧scaledPotential d (parameterStrip E q)<η n
      rw[h];exact hq.1
  have hConn(n:ℕ):IsPreconnected (K n):=by
    change IsPreconnected (closure (A n))
    rw[hImage]
    apply IsPreconnected.closure
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      ((continuousOn_parameterStrip E).mono (fun q hq=>hq.1.1))
  have hCompact(n:ℕ):IsCompact (K n):=by
    let S:Set ℂ:={z|greenPotential d z 0≤η n}
    have hS:IsCompact S:=Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_parameterPotential d hd) continuous_const)
      (isBounded_parameterPotential_sublevel hd (η n))
    have hsub:A n⊆S:=by
      intro z hz
      have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
      have hG:=greenPotential_nonneg d hd z 0
      have h:=hz.2
      dsimp[scaledPotential] at h
      change greenPotential d z 0≤η n
      nlinarith
    exact hS.of_isClosed_subset isClosed_closure (closure_minimal hsub hS.isClosed)
  have hAnti:Antitone K:=by
    intro n m hnm
    apply closure_mono
    intro z hz
    have he:η m≤η n:=by
      dsimp[η]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    exact ⟨hz.1,hz.2.trans_le he⟩
  have hDir:Directed (·⊇·) K:=fun i j=>⟨max i j,hAnti (le_max_left _ _),hAnti (le_max_right _ _)⟩
  have hInter:(⋂n,K n)=frontier (multibrotSet d):=by
    ext z;constructor
    · intro hz
      have hE:z∈closure (multibrotSet d)ᶜ:=by
        have hSub:A 0⊆(multibrotSet d)ᶜ:=by
          intro w hw
          rw[←scaled_positive_eq_exterior hd E]
          exact hw.1
        exact closure_mono hSub (mem_iInter.1 hz 0)
      have hAll:∀n,scaledPotential d z≤η n:=by
        intro n
        have hCl:IsClosed {w|scaledPotential d w≤η n}:=isClosed_le (continuous_scaledPotential hd) continuous_const
        have hsub : A n ⊆ {w | scaledPotential d w ≤ η n} :=
          fun _ hw => hw.2.le
        exact closure_minimal hsub hCl (mem_iInter.1 hz n)
      have hLE:scaledPotential d z≤0:=ge_of_tendsto' hηlim hAll
      have hzM:z∈multibrotSet d:=by
        by_contra hzN
        have hh:z∈{w|0<scaledPotential d w}:=by rwa[scaled_positive_eq_exterior hd E]
        exact hLE.not_gt hh
      rw[frontier_eq_closure_inter_closure,(isClosed_multibrotSet d).closure_eq]
      exact ⟨hzM,hE⟩
    · intro hz
      rw[frontier_eq_closure_inter_closure,(isClosed_multibrotSet d).closure_eq] at hz
      have hZ:scaledPotential d z=0:=by simp[scaledPotential,greenPotential_zero_of_mem hd hz.1]
      apply mem_iInter.2
      intro n
      let U:Set ℂ:={w|scaledPotential d w<η n}
      have hU:IsOpen U:=isOpen_lt (continuous_scaledPotential hd) continuous_const
      have hzU:z∈U:=by change scaledPotential d z<η n;rw[hZ];exact hη n
      have hEQ:(multibrotSet d)ᶜ∩U=A n:=by
        rw[←scaled_positive_eq_exterior hd E];rfl
      change z ∈ closure (A n)
      rw [← hEQ]
      exact hU.closure_inter ⟨hz.2, hzU⟩
  rw[←hInter]
  exact TauCeti.isPreconnected_iInter_of_directed hDir hCompact hConn

end GeneralMultibrot.ActualPrimitiveModelFrontierConnected

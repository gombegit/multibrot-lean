/-
Every all-repelling connected unicritical polynomial has a genuine
dividing fixed point. There are d distinct true fixed points, but only
d−1 fixed external phases. Actual repelling periodic-ray accessibility
and uniqueness of landing force at least one nonfixed ray at a fixed
point. This supplies a genuine initial Yoccoz portrait without tuning.
-/
module
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.CenterTransversality

@[expose] public section
noncomputable section
open Set Filter Metric Topology Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualDividingFixedPoint
set_option maxHeartbeats 2000000

/-- Exactly d distinct actual fixed points if all fixed multipliers
differ from one (in particular in the all-repelling case). -/
theorem distinct_fixed_points {d:ℕ} (hd:2≤d) {c:ℂ}
    (hRep:∀z:ℂ,orbitPoint d c z 1=z→1<‖cycleMultiplier d c z 1‖):
    ∃S:Finset ℂ,S.card=d∧∀z:ℂ,z∈S↔orbitPoint d c z 1=z:=by
  classical
  let P:=formalOrbit d c 1-X
  obtain ⟨hmon,hdeg⟩:=monic_degree_formalOrbit hd 1 c
  rw [pow_one] at hdeg
  have hPdeg:P.natDegree=d:=by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,hdeg];omega),hdeg]
  have hP0:P≠0:=by intro h;rw [h,natDegree_zero] at hPdeg;omega
  have hP(z:ℂ):P.IsRoot z↔orbitPoint d c z 1=z:=by
    change P.eval z=0↔_
    dsimp [P]
    rw [eval_sub,eval_formalOrbit,eval_X,sub_eq_zero]
  have hD(z:ℂ)(hz:P.IsRoot z):¬P.derivative.IsRoot z:=by
    have hNC:cycleMultiplier d c z 1≠1:=by
      intro h
      have hR:=hRep z ((hP z).1 hz)
      rw [h,norm_one] at hR
      exact (lt_irrefl 1) hR
    have hh:HasDerivAt (fun w=>P.eval w) (cycleMultiplier d c z 1-1) z:=by
      simpa only [P,eval_sub,eval_formalOrbit,eval_X] using
        ((hasDerivAt_orbitPoint d c z 1).fun_sub (hasDerivAt_id' z))
    have he:=hh.unique (P.hasDerivAt z)
    change P.derivative.eval z≠0
    rw [←he]
    exact sub_ne_zero.mpr hNC
  have hmult(z:ℂ)(hz:P.IsRoot z):P.rootMultiplicity z=1:=by
    have hm:P.derivative.rootMultiplicity z=0:=rootMultiplicity_eq_zero (hD z hz)
    rw [derivative_rootMultiplicity_of_root hz] at hm
    have hp:0<P.rootMultiplicity z:=(rootMultiplicity_pos hP0).2 hz
    omega
  have hnodup:P.roots.Nodup:=by
    apply Multiset.nodup_iff_count_eq_one.2
    intro z hz
    rw [count_roots]
    exact hmult z (isRoot_of_mem_roots hz)
  refine ⟨P.roots.toFinset,by rw [Multiset.toFinset_card_of_nodup hnodup,←(IsAlgClosed.splits P).natDegree_eq_card_roots,hPdeg],?_⟩
  intro z
  rw [Multiset.mem_toFinset,mem_roots hP0,hP]

/-- Genuine dividing fixed point with a periodic external phase
which is not fixed by the degree-d circle covering. -/
theorem actual_dividing_fixed_point_exists {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d)
    (hRep:∀z:ℂ,orbitPoint d c z 1=z→1<‖cycleMultiplier d c z 1‖):
    ∃z:ℂ,orbitPoint d c z 1=z∧1<‖cycleMultiplier d c z 1‖∧
      ∃u:ℂ,‖u‖=1∧(∃m:ℕ,0<m∧u^(d^m)=u)∧u^d≠u∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=by
  classical
  obtain ⟨S,hCard,hS⟩:=distinct_fixed_points hd hRep
  have hAccess(z:S):∃u:ℂ,‖u‖=1∧(∃m:ℕ,0<m∧u^(d^m)=u)∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (z:ℂ)):=
    repelling_periodic_ray_accessible hd (by norm_num) (globalChart d hd) hc ((hS z).1 z.2) (hRep z ((hS z).1 z.2))
  choose u hu using hAccess
  by_contra hNo
  have hFixed(z:S):(u z)^d=u z:=by
    by_contra hN
    exact hNo ⟨z,(hS z).1 z.2,hRep z ((hS z).1 z.2),u z,(hu z).1,(hu z).2.1,hN,(hu z).2.2⟩
  let e:S→{w:ℂ//w^(d-1)=1}:=fun z=>⟨u z,by
    have he:=hFixed z
    rw [show d=d-1+1 by omega,pow_succ] at he
    have hU:u z≠0:=norm_ne_zero_iff.1 (by rw [(hu z).1];norm_num)
    exact mul_right_cancel₀ hU (by simpa using he)⟩
  have hI:Injective e:=by
    intro a b h
    have he:u a=u b:=congrArg Subtype.val h
    have ha: Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u b)) (𝓝[>] 0) (𝓝 (a:ℂ)):=by
      rw [←he];exact (hu a).2.2
    exact Subtype.ext (tendsto_nhds_unique ha (hu b).2.2)
  have hCount:=powerFiber_natCard (d-1) (by omega:0<d-1) (1:ℂ) one_ne_zero
  letI:Finite {w:ℂ//w^(d-1)=1}:=Nat.finite_of_card_ne_zero (by rw [hCount];omega)
  have hle:=Nat.card_le_card_of_injective e hI
  have hSCard:Nat.card ↥S=d:=by rw [Nat.card_eq_fintype_card,Fintype.card_coe,hCard]
  rw [hSCard,hCount] at hle
  omega

end GeneralMultibrot.ActualDividingFixedPoint

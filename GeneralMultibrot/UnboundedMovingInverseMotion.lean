/- True inverse motion over an arbitrary marked avoiding target.
Every selected iterate root is continued holomorphically, preserving
the labelled moving vertices and finite cycle. This is the actual
degree-d version of the inverse motion needed for (7.2). -/
module
public import GeneralMultibrot.UnboundedActualCapMotionLift
public import GeneralMultibrot.UnboundedMotionRelativeQI
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCapMotionLift GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingInverseMotion
set_option maxHeartbeats 2500000

theorem actual_inverse_marked_motion {d:ℕ}(hd:0<d)(m:ℕ)
    {c:ℂ→ℂ}(hc:DifferentiableOn ℂ c (ball 0 1))
    {ι:Type*}(w:ι→ℂ→ℂ)(a:ℤ→ℂ→ℂ)
    (hwD:∀i,DifferentiableOn ℂ (w i) (ball 0 1))
    (haD:∀i,DifferentiableOn ℂ (a i) (ball 0 1))
    (hwI:∀i j,∀s∈ball (0:ℂ) 1,w i s=w j s→EqOn (w i) (w j) (ball 0 1))
    (hwP:∀s∈ball (0:ℂ) 1,MapsTo (criticalIter d (c s)) (range fun i=>w i s) (range fun i=>w i s))
    (haP:∀s∈ball (0:ℂ) 1,∀i,(criticalIter d (c s))^[m] (a i s)=a (i+m) s)
    (M:Motion)(hwM:∀i,∀s∈ball (0:ℂ) 1,M.H s (w i 0)=w i s)
    (haM:∀i,∀s∈ball (0:ℂ) 1,M.H s (a i 0)=a i s)
    (O:Set ℂ)(hOW:Disjoint O (range fun i=>w i 0))(hOa:∀i,a i 0∈O)
    (hOcrit:∀s∈ball (0:ℂ) 1,∀x∈O,M.H s x∉criticalValueSet d (c s) m):
    ∃G:Motion,
      (∀i,∀s∈ball (0:ℂ) 1,G.H s (w i 0)=w i s)∧
      (∀i,∀s∈ball (0:ℂ) 1,G.H s (a i 0)=a i s)∧
      (∀s∈ball (0:ℂ) 1,∀x,(criticalIter d (c 0))^[m] x∈O →
        (criticalIter d (c s))^[m] (G.H s x)=M.H s ((criticalIter d (c 0))^[m] x)):=by
  let Γ:O→ℂ→ℂ:=fun x s=>M.H s x
  have hΓ:∀x,DifferentiableOn ℂ (Γ x) (ball 0 1):=fun x=>M.hol x
  have hΓI:∀x y,∀s∈ball (0:ℂ) 1,Γ x s=Γ y s→EqOn (Γ x) (Γ y) (ball 0 1):=by
    intro x y s hs he
    have he':x=y:=Subtype.ext ((M.H s).injective he)
    subst y
    intro _ _;rfl
  have hΓMark:∀(x:O) i,∀s∈ball (0:ℂ) 1,(criticalIter d (c s))^[m] (w i s)≠Γ x s:=by
    intro x i s hs he
    obtain ⟨j,hj⟩:=(hwP s hs).iterate m (show w i s∈range fun j=>w j s from ⟨i,rfl⟩)
    have he':x.1=w j 0:=(M.H s).injective (by rw [hwM j s hs];exact he.symm.trans hj.symm)
    exact disjoint_left.1 hOW x.2 ⟨j,he'.symm⟩
  obtain ⟨G,hRoot,hW⟩:=actual_cap_marked_motion hd m hc Γ w hΓ hwD hΓI hwI
    (fun x s hs=>hOcrit s hs x x.2) hΓMark
  have hG:∀ s∈ball (0:ℂ) 1,∀x,(criticalIter d (c 0))^[m] x∈O →
      (criticalIter d (c s))^[m] (G.H s x)=M.H s ((criticalIter d (c 0))^[m] x):=by
    intro s hs x hx
    exact hRoot ⟨(criticalIter d (c 0))^[m] x,hx⟩ x (by simp [Γ,M.start]) s hs
  refine ⟨G,hW,?_,hG⟩
  intro i
  have ha0:(criticalIter d (c 0))^[m] (a i 0)=a (i+m) 0:=haP 0 (mem_ball_self one_pos) i
  have hEq:∀s∈ball (0:ℂ) 1,(criticalIter d (c s))^[m] (G.H s (a i 0))=a (i+m) s:=by
    intro s hs
    rw [hG s hs _ (ha0.symm ▸ hOa _),ha0,haM _ s hs]
  exact moving_iterate_roots_eqOn hd m (convex_ball (0:ℂ) 1).isPreconnected hc.continuousOn
    (G.hol (a i 0)).continuousOn (haD i).continuousOn hEq
    (fun s hs=>haP s hs i)
    (fun s hs=>by rw [←haM _ s hs];exact hOcrit s hs _ (hOa _))
    (mem_ball_self one_pos) (G.start (a i 0))

end GeneralMultibrot.UnboundedMovingInverseMotion

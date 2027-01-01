/- Exact based class reduction: a single calibrated reference
arm and the actual pairwise rank-cap classes suffice to
transport all other arms, even when a normalized comparison
does NOT map their full physical rays pointwise. -/
module
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
@[expose] public section
noncomputable section
open Set Topology Function Metric
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_full_arm_inverse_cancel {O:Set ℂ}{p x:ℂ}{g:ℝ→ℂ}(G:FullPath O p x g):
    Lnd O (join g (reversePath g)) (fun _=>p):=by
  let v:ℝ→ℝ:=fun t=>min (2*t) (2-2*t)
  have hv:Continuous v:=by dsimp[v];fun_prop
  have hvM:MapsTo v I₁ I₁:=by
    intro t ht
    change 0≤min (2*t) (2-2*t)∧min (2*t) (2-2*t)≤1
    refine ⟨le_min (by linarith[ht.1]) (by linarith[ht.2]),?_⟩
    by_cases h:t≤1/2
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith[not_le.1 h])
  let F:=fun z:ℝ×ℝ=>(1-z.1)*v z.2
  have hFc:Continuous F:=by dsimp[F];fun_prop
  have hFm:MapsTo F (I₁×ˢI₁) I₁:=by
    intro z hz
    have h:=hvM hz.2
    refine ⟨mul_nonneg (sub_nonneg.2 hz.1.2) h.1,?_⟩
    exact (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.2 hz.1.2)).trans (by linarith[hz.1.1])
  let H:=g∘F
  have hH:ContinuousOn H (I₁×ˢI₁):=G.1.comp hFc.continuousOn hFm
  refine ⟨H,hH,(G.2.1.comp hFm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    constructor
    · change g ((1-0)*v t)=join g (reversePath g) t
      rw[sub_zero,one_mul]
      by_cases he:t≤1/2
      · rw[show v t=2*t by dsimp[v];exact min_eq_left (by linarith)]
        rw[join,if_pos he]
      · rw[show v t=2-2*t by dsimp[v];exact min_eq_right (by linarith[not_le.1 he])]
        dsimp[join,reversePath]
        rw[if_neg he]
        congr 1
        ring
    · change g ((1-1)*v t)=p
      rw[sub_self,zero_mul,G.2.2.1]
  · intro s hs
    constructor
    · change g ((1-s)*v 0)=join g (reversePath g) 0
      norm_num[v,join]
    · change g ((1-s)*v 1)=join g (reversePath g) 1
      norm_num[v,join,reversePath]

theorem actual_landed_left_const {O:Set ℂ}{p x:ℂ}{g:ℝ→ℂ}(G:LandedPath O p x g):
    Lnd O (join (fun _=>p) g) g:=by
  let u:ℝ→ℝ:=fun t=>max 0 (2*t-1)
  have hUc:Continuous u:=by dsimp[u];fun_prop
  have hU:MapsTo u I₁ I₁:=by
    intro t ht
    exact ⟨le_max_left _ _,max_le zero_le_one (by linarith[ht.2])⟩
  have hU':MapsTo u I₀ I₀:=by
    intro t ht
    exact ⟨le_max_left _ _,max_lt_iff.2 ⟨zero_lt_one,by linarith[ht.2]⟩⟩
  have H:=Lnd.reparam G.1 G.2.1 hUc.continuousOn continuous_id.continuousOn
    hU (mapsTo_id _) hU' (mapsTo_id _) (by norm_num[u]) (by norm_num[u])
  refine H.congr ?_ (fun t _=>rfl)
  intro t ht
  change g (u t)=join (fun _=>p) g t
  by_cases he:t≤1/2
  · rw[show u t=0 by dsimp[u];exact max_eq_left (by linarith),G.2.2.1]
    rw[join,if_pos he]
  · rw[show u t=2*t-1 by dsimp[u];exact max_eq_right (by linarith[not_le.1 he])]
    rw[join,if_neg he]

theorem actual_reference_arm_cancel {O:Set ℂ}{p x y:ℂ}{r g:ℝ→ℂ}
    (R:FullPath O p x r)(G:LandedPath O p y g):
    Lnd O (join r (join (reversePath r) g)) g:=by
  have hR:=actual_full_arm_inverse_cancel R
  have hA:=actual_landed_concat_assoc R R.reverse G
  have hB:=hR.cat (Lnd.refl G.1 G.2.1)
    (by rw[join_one];exact R.reverse.2.2.2.trans G.2.2.1.symm)
  exact hA.symm.trans (hB.trans (actual_landed_left_const G))

theorem actual_shared_reference_arm_transport {O:Set ℂ}{p x y:ℂ}{r s g h:ℝ→ℂ}
    (R:FullPath O p x r)(S:FullPath O p x s)
    (G:LandedPath O p y g)(H:LandedPath O p y h)
    (hRef:Lnd O r s)
    (hRelative:Lnd O (join (reversePath r) g) (join (reversePath s) h)):
    Lnd O g h:=by
  have E:r 1=join (reversePath r) g 0:=by
    rw[join_zero];simp[reversePath]
  exact (actual_reference_arm_cancel R G).symm.trans
    ((hRef.cat hRelative E).trans (actual_reference_arm_cancel S H))

end GeneralMultibrot.ActualB13LandedPathClass

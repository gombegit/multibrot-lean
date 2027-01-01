/- Every non-erased gap loop factor transports by the same
finite calibrated F that already transports its two true high
arms. Their whole ordered product transports, and then the
larger high-arm reference does too; no extra dictionary or
geometric assertion about the gap's punctures is made. -/
module
public import GeneralMultibrot.ActualB13ForwardRankHighArmExactGaps
public import GeneralMultibrot.ActualB13LandedPathClassOperations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_one_F_exact_gap_loop_transport
    {O O':Set ℂ}{k:ℕ}(F:ℂ→ℂ){p p':ℂ}(x y:ℕ→ℂ)
    (L R L' R':ℕ→ℝ→ℂ)
    (hp:p∈O)(hp':p'∈O')(hF0:F p=p')
    (hL:∀j≤k,FullPath O p (x j) (L j))
    (hR:∀j<k,FullPath O p (x (j+1)) (R j))
    (hL':∀j≤k,FullPath O' p' (y j) (L' j))
    (hR':∀j<k,FullPath O' p' (y (j+1)) (R' j))
    (hLC:∀j≤k,Lnd O' (F ∘ L j) (L' j))
    (hRC:∀j<k,Lnd O' (F∘R j) (R' j))
    {H H':ℝ→ℂ}{a a':ℂ}(hH:FullPath O p a H)(hH':FullPath O' p' a' H')
    (hHC:Lnd O' (F∘H) H'):
    let gap:=fun j=>join (R j) (reversePath (L (j+1)))
    let gap':=fun j=>join (R' j) (reversePath (L' (j+1)))
    Lnd O' (F∘join (capChain p gap k) H)
      (join (capChain p' gap' k) H'):=by
  intro gap gap'
  have hG(j:ℕ)(hj:j<k):FullPath O p p (gap j):=
    (hR j hj).cat ((hL (j+1) (by omega)).reverse)
  have hG'(j:ℕ)(hj:j<k):FullPath O' p' p' (gap' j):=
    (hR' j hj).cat ((hL' (j+1) (by omega)).reverse)
  have hGap(j:ℕ)(hj:j<k):Lnd O' (F∘gap j) (gap' j):=by
    have hEnd:(F ∘ L (j+1)) 1∈O':=by
      rw[(hLC _ (by omega)).ends.2]
      exact (hL' _ (by omega)).2.1 oI
    have hRev:Lnd O' (F∘reversePath (L (j+1))) (reversePath (L' (j+1))):=by
      exact ((hLC _ (by omega)).reverse hEnd).congr (fun _ _=>rfl) (fun _ _=>rfl)
    have he:(F∘R j) 1=(F∘reversePath (L (j+1))) 0:=by
      change F (R j 1)=F (L (j+1) (1-0))
      rw[sub_zero,(hR j hj).2.2.2,(hL _ (by omega)).2.2.2]
    change Lnd O' (F∘join (R j) (reversePath (L (j+1))))
      (join (R' j) (reversePath (L' (j+1))))
    rw[comp_join_eq]
    exact (hRC j hj).cat hRev he
  have hChain:=actual_finite_cap_chain_transport (fun _=>p) (fun _=>p') gap gap' F hp hp' hF0 hG hG' hGap
  have hPath:=actual_cap_chain_full_path (n:=k) (fun _=>p) gap hp hG
  have he:(F∘capChain p gap k) 1=(F∘H) 0:=by
    change F (capChain p gap k 1)=F (H 0)
    rw[hPath.2.2.2,hH.2.2.1]
  rw[comp_join_eq]
  exact hChain.cat hHC he

end GeneralMultibrot.ActualNormalizedFilledEnd

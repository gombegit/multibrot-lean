/- Exact original value-phase residues of an N-return chart.
For a true period-Np dividing orbit the zero-anchor is the
(Np-1)-fold iterate of its actual critical-value divider.
Its relative value phases are exactly N(i+1)-1, not i and
not an independently chosen cyclic mark. The actual paired
complete original ray families therefore apply to the literal
relative model mark source family. -/
module
public import GeneralMultibrot.ActualB13OriginalRelativeOrbitPhaseFamily
public import GeneralMultibrot.LittleReturnGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000

theorem actual_original_relative_value_residue {d N p:ℕ}(hN:0<N)(hp:0<p)
    {c y:ℂ}(hy:(criticalIter d c)^[N*p] y=y)(i:ℕ):
    (criticalIter d c)^[N*(i+1)] ((criticalIter d c)^[N*p-1] y)=
      (criticalIter d c)^[N*(i+1)-1] y:=by
  have hp₀:0<N*p:=Nat.mul_pos hN hp
  have hi₀:0<N*(i+1):=Nat.mul_pos hN (by omega)
  rw[←iterate_add_apply,show N*(i+1)+(N*p-1)=N*(i+1)-1+N*p by omega,
    iterate_add_apply,hy]

theorem actual_original_stage_zero_anchor_in_child {d P q:ℕ}(hP:0<P)(hq:0<q)
    {c y:ℂ}(L:LittleReturn d c (P*q))
    (hy:(criticalIter d c)^[P] y=y)
    (hyK:y∈criticalIter d c '' littleFill L):
    (criticalIter d c)^[P-1] y∈littleFill L:=by
  let f:=criticalIter d c
  obtain ⟨z,hz,he⟩:=hyK
  have hFix:f^[P*(q-1)] y=y:=(show IsPeriodicPt f P y from hy).mul_const (q-1)
  have hMul:P*q-1=(P-1)+P*(q-1):=by
    have he:q=(q-1)+1:=by omega
    calc
      P*q-1=P*((q-1)+1)-1:=by rw[←he]
      _=(P-1)+P*(q-1):=by rw[Nat.mul_add,Nat.mul_one];omega
  have hZ:f^[P-1] y=f^[P*q-1] y:=by rw[hMul,iterate_add_apply,hFix]
  rw[hZ,←he,←iterate_succ_apply,show (P*q-1).succ=P*q by have:=Nat.mul_pos hP hq;omega]
  exact littleFill_return_invariant L hz

theorem actual_original_paired_relative_stage_phase_family {d N p q:ℕ}(hd:2≤d)
    (hN:0<N)(hp:0<p)(hq:0<q)
    {a b x y u:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x (N*p))(hy:ExactPeriodicPoint d b y (N*p))
    (hu:‖u‖=1)(hFix:u^(d^((N*p)*q))=u)
    (hA:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b u) (𝓝[>]0) (𝓝 y)):
    let X:=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)] ((criticalIter d a)^[N*p-1] x))
    let Y:=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)] ((criticalIter d b)^[N*p-1] y))
    Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y∧
    Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d 0 ((N*p)*q)∧
    Prod.fst '' actualRayLandingPairs hd b Y⊆eventualPhaseSet d 0 ((N*p)*q):=by
  intro X Y
  have hX:X=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)-1] x):=by
    dsimp[X];congr 1;funext i;exact actual_original_relative_value_residue hN hp hx.periodic.2 i.val
  have hY:Y=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)-1] y):=by
    dsimp[Y];congr 1;funext i;exact actual_original_relative_value_residue hN hp hy.periodic.2 i.val
  obtain ⟨hEq,hEnvA,hEnvB,_⟩:=actual_original_paired_relative_orbit_phase_family hd (Nat.mul_pos (Nat.mul_pos hN hp) hq)
    ha hb hCut hx hy hu hFix hA hB (fun i:Fin p=>N*(i.val+1)-1)
  rw[hX,hY]
  exact ⟨hEq,hEnvA,hEnvB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

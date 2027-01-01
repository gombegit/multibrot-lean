/- Actual small smooth finite marked configuration move, with
compact support and exact translation germs at all moved marks. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothMarkedBump
public import GeneralMultibrot.ActualAKLSPolynomialQCLift

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open NoWanderingDomains GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.ActualPrimitiveSmoothMarkedBump
namespace GeneralMultibrot.ActualPrimitiveSmoothMarkedStep
set_option maxHeartbeats 5000000
set_option autoImplicit false
variable {r:ℝ}(C:Cut r)

def move : (n:ℕ)→(Fin n→ℂ)→(Fin n→ℂ)→ℂ→ℂ
  | 0, _, _ => id
  | n+1, x, y => C.bump (x 0) (y 0) ∘ move n (x∘Fin.succ) (y∘Fin.succ)

theorem move_off:∀(n:ℕ)(x y:Fin n→ℂ)(z:ℂ),
    (∀i,r≤dist z (x i))→move C n x y z=z:=by
  intro n
  induction n with
  |zero=>intro x y z hz;rfl
  |succ n ih=>
    intro x y z hz
    change C.bump (x 0) (y 0) (move C n (x∘Fin.succ) (y∘Fin.succ) z)=z
    rw[ih (x∘Fin.succ) (y∘Fin.succ) z (fun i=>hz i.succ),C.bump_off (hz 0)]

theorem move_same:∀(n:ℕ)(x:Fin n→ℂ),move C n x x=id:=by
  intro n
  induction n with
  |zero=>intro x;rfl
  |succ n ih=>intro x;change C.bump (x 0) (x 0)∘move C n (x∘Fin.succ) (x∘Fin.succ)=id
              rw[ih];funext z;simp[Cut.bump]

theorem move_qc:∀(n:ℕ)(x y:Fin n→ℂ),
    (∀i,dist (y i) (x i)≤C.δ)→∃β:BeltramiCoeff,IsQCAnalytic (move C n x y) β:=by
  intro n
  induction n with
  |zero=>
    intro x y h
    obtain ⟨β,hβ,_⟩:=actual_affine_QC_one (a:=1) one_ne_zero 0
    exact ⟨β,by simpa[move] using! hβ⟩
  |succ n ih=>
    intro x y h
    obtain ⟨β,hβ⟩:=C.bump_qc (h 0)
    obtain ⟨γ,hγ⟩:=ih (x∘Fin.succ) (y∘Fin.succ) (fun i=>h i.succ)
    obtain ⟨δ,hδ,_⟩:=actual_qc_comp_bound hβ hγ
    exact ⟨δ,hδ⟩

theorem move_continuous {B:Type*}[TopologicalSpace B]:
    ∀(n:ℕ)(x y:B→Fin n→ℂ),
    (∀i,Continuous (fun b=>x b i))→(∀i,Continuous (fun b=>y b i))→
    Continuous (fun p:B × ℂ=>move C n (x p.1) (y p.1) p.2):=by
  intro n
  induction n with
  |zero=>intros;exact continuous_snd
  |succ n ih=>
    intro x y hx hy
    have hC:=ih (fun b=>x b∘Fin.succ) (fun b=>y b∘Fin.succ)
      (fun i=>hx i.succ) (fun i=>hy i.succ)
    change Continuous (fun p:B × ℂ=>C.bump (x p.1 0) (y p.1 0)
      (move C n (x p.1∘Fin.succ) (y p.1∘Fin.succ) p.2))
    exact C.bump_cont.comp ((((hx 0).comp continuous_fst).prodMk ((hy 0).comp continuous_fst)).prodMk hC)

theorem move_off_near {n:ℕ}{x y:Fin n→ℂ}{z:ℂ}(h:∀i,r<dist z (x i)):
    move C n x y =ᶠ[𝓝 z] id:=by
  have he:∀ᶠ w in 𝓝 z,∀i:Fin n,r<dist w (x i):=
    (eventually_all_finite (finite_univ (α:=Fin n))).2 (fun i hi=>
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (h i))
      |>.mono (fun w hw i=>hw i (mem_univ i))
  filter_upwards[he] with w hw
  exact move_off C n x y w (fun i=>(hw i).le)

theorem move_mark_translation (hr:0<r):
    ∀(n:ℕ)(x y:Fin n→ℂ),
      (∀i,dist (y i) (x i)≤C.δ)→
      (∀i j,i≠j→2*r≤dist (x i) (x j))→
      ∀i,move C n x y =ᶠ[𝓝 (x i)] fun z=>z+y i-x i:=by
  intro n
  induction n with
  |zero=>intro x y hN hS i;exact Fin.elim0 i
  |succ n ih=>
    intro x y hN hS i
    refine Fin.cases ?_ (fun j=>?_) i
    · have hOff:∀j:Fin n,r<dist (x 0) ((x∘Fin.succ) j):=
        fun j=>(by linarith: r<2*r).trans_le (hS 0 j.succ (Fin.succ_ne_zero j).symm)
      filter_upwards[move_off_near C (y:=y∘Fin.succ) hOff,C.bump_near_translation (x:=x 0) (y:=y 0) hr] with z hz ht
      change C.bump (x 0) (y 0) (move C n (x∘Fin.succ) (y∘Fin.succ) z)=_
      rw[hz];exact ht
    · let P:=move C n (x∘Fin.succ) (y∘Fin.succ)
      have hSep:∀i k:Fin n,i≠k→2*r≤dist ((x∘Fin.succ) i) ((x∘Fin.succ) k):=
        fun i k h=>hS i.succ k.succ (fun e=>h (Fin.succ_injective _ e))
      have hG:P=ᶠ[𝓝 (x j.succ)] fun z=>z+y j.succ-x j.succ:=
        ih _ _ (fun i=>hN i.succ) hSep j
      have hG0:P (x j.succ)=y j.succ:=by simpa using hG.self_of_nhds
      have hD:r<dist (y j.succ) (x 0):=by
        have hT:=dist_triangle (x j.succ) (y j.succ) (x 0)
        rw[dist_comm (x j.succ) (y j.succ)] at hT
        linarith[hS j.succ 0 (Fin.succ_ne_zero j),hN j.succ,C.δle]
      obtain ⟨β,hβ⟩:=move_qc C n (x∘Fin.succ) (y∘Fin.succ) (fun i=>hN i.succ)
      have hP:Continuous P:=hβ.1.1.continuous
      have hOff:=C.bump_near_identity (x:=x 0) (y:=y 0) hD
      have hT:Tendsto P (𝓝 (x j.succ)) (𝓝 (y j.succ)):=by
        rw[←hG0];exact hP.continuousAt
      filter_upwards[hG,hOff.comp_tendsto hT] with z hz ho
      change C.bump (x 0) (y 0) (P z)=_
      exact ho.trans hz

theorem move_marks (hr:0<r){n:ℕ}{x y:Fin n→ℂ}(hN:∀i,dist (y i) (x i)≤C.δ)
    (hS:∀i j,i≠j→2*r≤dist (x i) (x j)) (i:Fin n):move C n x y (x i)=y i:=by
  have h:=(move_mark_translation C hr n x y hN hS i).self_of_nhds
  simpa using h

end GeneralMultibrot.ActualPrimitiveSmoothMarkedStep

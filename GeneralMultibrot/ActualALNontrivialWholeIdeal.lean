/- Both entire ordinary ideal intervals of a genuine
nontrivial Arc are disjoint even for the same physical
inner end with a nontrivial turn. This distinguishes
actual lifted end intervals rather than names alone.
Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.ActualALWholeOrdinaryIntervals

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

theorem actual_AL_nontrivial_whole_ideal_disjoint {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(D:Arc P h)
    {base:ι}{U U':ℂ→ℂ}(L:Lift (P D.e) (P base) (h D.e) (h base) U U'):
    Disjoint (range (hpEndMark H L)) (range (hpEndMark H (D.L.symm.trans L))):=by
  by_contra hd
  obtain ⟨w,⟨x,hx⟩,⟨y,hy⟩⟩:=not_disjoint_iff.mp hd
  let M₀:HPOrdinaryPoint H base w:=⟨D.e,U,U',L,x,
    by rw [←hx];exact (hpEndOrdinaryPoint H L x).nz,
    by rw [←hx];exact (hpEndOrdinaryPoint H L x).lim⟩
  let M₁:HPOrdinaryPoint H base w:=⟨D.f,U∘D.T',D.T∘U',D.L.symm.trans L,y,
    by rw [←hy];exact (hpEndOrdinaryPoint H (D.L.symm.trans L) y).nz,
    by rw [←hy];exact (hpEndOrdinaryPoint H (D.L.symm.trans L) y).lim⟩
  obtain ⟨he,n,_,hn⟩:=actual_shared_HP_ordinary_point H M₀ M₁
  have he:D.e=D.f:=he
  let z:ℂ:=(h D.e/4:ℝ)*I
  have hz:z∈S (h D.e/2):=by
    change 0<z.im∧z.im<h D.e/2
    rw [show z.im=h D.e/4 by simp [z]]
    constructor <;> linarith [H.pos D.e]
  have hz':z∈S (h D.e):=⟨hz.1,hz.2.trans (half_lt_self (H.pos _))⟩
  have hzn:z+n∈S (h D.f):=he ▸ add_mem hz' n
  have hT:U z=U (D.T' (z+n)):=hn z hz'
  have hEq:z=D.T' (z+n):=by
    have hh:=congrArg U' hT
    rwa [L.l _ hz',L.l _ (D.L.m' hzn)] at hh
  have hDz:D.T z=z+n:=(congrArg D.T hEq).trans (D.L.r _ hzn)
  exact D.N _ hz (by rw [hDz,←he];exact add_mem hz n)

end GeneralMultibrot.ActualALMeasuredSelection

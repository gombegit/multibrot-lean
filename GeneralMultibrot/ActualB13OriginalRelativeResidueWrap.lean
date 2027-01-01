/- A fully relative raw stage can have more value phases
than the older divider's true relative period p. Every
absolute residue N(i+1)-1 therefore wraps to the SAME
literal older relative value orbit at i mod p. The wrap is
proved by the true physical return, not by a symbolic
phase equality or an independently chosen access. -/
module
public import GeneralMultibrot.ActualB13OriginalRelativeStageResidues
@[expose] public section
noncomputable section
open Set Function Complex
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_original_relative_residue_wrap {d N p:ℕ}(hN:0<N)(hp:0<p)
    {c y:ℂ}(hy:(criticalIter d c)^[N*p] y=y)(i:ℕ):
    let f:=criticalIter d c
    let z₀:=f^[N*p-1] y
    f^[N*(i+1)-1] y=f^[N*(i%p+1)] z₀:=by
  intro f z₀
  let F:=f^[N]
  have hPer:F^[p] z₀=z₀:=by
    change (f^[N])^[p] (f^[N*p-1] y)=f^[N*p-1] y
    rw[←Function.iterate_mul,←iterate_add_apply,add_comm,iterate_add_apply,hy]
  have hMul:F^[p*(i/p)] z₀=z₀:=(show IsPeriodicPt F p z₀ from hPer).mul_const (i/p)
  have hi:i+1=i%p+1+p*(i/p):=by have H:=Nat.mod_add_div i p;omega
  have hWrap:F^[i+1] z₀=F^[i%p+1] z₀:=by
    rw[hi,iterate_add_apply,hMul]
  rw[←actual_original_relative_value_residue hN hp hy i]
  change f^[N*(i+1)] z₀=f^[N*(i%p+1)] z₀
  rw[Function.iterate_mul,Function.iterate_mul]
  exact hWrap

theorem actual_original_relative_residue_mem_old_orbit {d N p:ℕ}(hN:0<N)(hp:0<p)
    {c y:ℂ}(hy:(criticalIter d c)^[N*p] y=y)(i:ℕ):
    (criticalIter d c)^[N*(i+1)-1] y∈
      range (fun j:Fin p=>(criticalIter d c)^[N*(j.val+1)] ((criticalIter d c)^[N*p-1] y)):=by
  refine ⟨⟨i%p,Nat.mod_lt i hp⟩,?_⟩
  exact (actual_original_relative_residue_wrap hN hp hy i).symm

end GeneralMultibrot.ActualNormalizedFilledEnd

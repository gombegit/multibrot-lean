/- Actual univalent inverse disks for an arbitrary proper unicritical
Jordan return, expressed in its genuine open Riemann power charts.
Unlike global polynomial root_disk, the construction keeps EVERY
intermediate backward point in the actual source U. -/
module
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualPostcriticalDiskLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualPrimitiveProperReturnInverseDisks
set_option maxHeartbeats 3000000

theorem actual_proper_return_root_disk {d:ℕ}(hd:2≤d)
    {F:ℂ→ℂ}{U V:Set ℂ}(hUV:U⊆V)(hMap:MapsTo F U V)
    (A:DiskCoordinates U 0)(B:DiskCoordinates V (F 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=ω*z^d):
    ∀n:ℕ,∀{x:ℂ→ℂ},DifferentiableOn ℂ x (ball 0 1)→MapsTo x (ball 0 1) V→
      (∀s∈ball (0:ℂ) 1,∀l:ℕ,x s≠F^[l] 0)→
      ∀{y₀:ℂ},F^[n] y₀=x 0→(∀j<n,F^[j] y₀∈U)→
      ∃g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1)∧g 0=y₀∧
        (∀s∈ball (0:ℂ) 1,F^[n] (g s)=x s)∧
        (∀s∈ball (0:ℂ) 1,∀j<n,F^[j] (g s)∈U):=by
  intro n
  induction n with
  | zero =>
    intro x hxd hx hAvoid y₀ hy hyU
    exact ⟨x,hxd,by simpa using hy.symm,fun _ _=>rfl,fun _ _ j hj=>by omega⟩
  | succ n ih =>
    intro x hxd hx hAvoid y₀ hy hyU
    have h0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
    have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw[hω];norm_num)
    let X:ℂ→ℂ:=fun s=>B.ψ (x s)/ω
    have hXd:DifferentiableOn ℂ X (ball 0 1):=(B.ψd.comp hxd hx).div_const _
    have hXN:∀s∈ball (0:ℂ) 1,X s≠0:=by
      intro s hs he
      have hψ:B.ψ (x s)=0:=(div_eq_zero_iff.1 he).resolve_right hω0
      have hF0:F 0∈V:=by rw[←B.φ0];exact B.φb.mapsTo h0
      have hEq:x s=F 0:=B.ψb.injOn (hx hs) hF0 (hψ.trans B.ψ0.symm)
      exact hAvoid s hs 1 (by simpa using hEq)
    obtain ⟨l,hl0,hld,hle⟩:=GeneralMultibrot.KoebeQuarter.exists_log hXd hXN
    let y₁:=F^[n] y₀
    have hy₁:y₁∈U:=hyU n (by omega)
    let v₀:=A.ψ y₁
    have hv₀:v₀∈ball (0:ℂ) 1:=A.ψb.mapsTo hy₁
    have hPow:v₀^d=X 0:=by
      have h:=hPower v₀ hv₀
      rw[A.left y₁ hy₁,show F y₁=x 0 by simpa[y₁,Function.iterate_succ_apply'] using hy] at h
      dsimp[X]
      apply (eq_div_iff hω0).2
      simpa [mul_comm] using h.symm
    let v(s:ℂ):ℂ:=v₀*exp (l s/(d:ℂ))
    have hdC:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
    have hVpow(s:ℂ)(hs:s∈ball (0:ℂ) 1):v s^d=X s:=by
      unfold v
      rw[mul_pow,←exp_nat_mul,hPow,show (d:ℂ)*(l s/(d:ℂ))=l s by field_simp,hle s hs]
      field_simp[hXN 0 h0]
    have hvMap:MapsTo v (ball 0 1) (ball 0 1):=by
      intro s hs
      have hNorm:‖v s‖^d<1:=by
        rw[←norm_pow,hVpow s hs]
        unfold X
        rw[norm_div,hω,div_one]
        exact mem_ball_zero_iff.1 (B.ψb.mapsTo (hx hs))
      apply mem_ball_zero_iff.2
      by_contra! hn
      exact hNorm.not_ge (one_le_pow₀ hn)
    have hvD:DifferentiableOn ℂ v (ball 0 1):=by
      intro s hs
      exact ((((hld s hs).differentiableAt.div_const (d:ℂ)).cexp).const_mul v₀).differentiableWithinAt
    let Y:=A.φ∘v
    have hYMap:MapsTo Y (ball 0 1) U:=A.φb.mapsTo.comp hvMap
    have hYD:DifferentiableOn ℂ Y (ball 0 1):=A.φd.comp hvD hvMap
    have hYEq(s:ℂ)(hs:s∈ball (0:ℂ) 1):F (Y s)=x s:=by
      apply B.ψb.injOn (hMap (hYMap hs)) (hx hs)
      change B.ψ (F (A.φ (v s)))=B.ψ (x s)
      rw[hPower (v s) (hvMap hs),hVpow s hs]
      unfold X
      rw[mul_div_cancel₀ _ hω0]
    have hY0:Y 0=y₁:=by
      simp[Y,v,v₀,hl0,A.left y₁ hy₁]
    have hYavoid:∀s∈ball (0:ℂ) 1,∀j:ℕ,Y s≠F^[j] 0:=by
      intro s hs j he
      apply hAvoid s hs (j+1)
      rw[Function.iterate_succ_apply',←he,hYEq s hs]
    obtain ⟨g,hg,hg0,hgEq,hgPath⟩:=ih hYD (hYMap.mono_right hUV) hYavoid
      (hY0.symm) (fun j hj=>hyU j (by omega))
    refine ⟨g,hg,hg0,fun s hs=>?_,fun s hs j hj=>?_⟩
    · rw[Function.iterate_succ_apply',hgEq s hs,hYEq s hs]
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh|hh
      · exact hgPath s hs j hh
      · rw[hh,hgEq s hs];exact hYMap hs

theorem actual_proper_return_inverse_disk {d:ℕ}(hd:2≤d)
    {F:ℂ→ℂ}{U V:Set ℂ}(hUV:U⊆V)(hMap:MapsTo F U V)
    (A:DiskCoordinates U 0)(B:DiskCoordinates V (F 0))
    {ω:ℂ}(hω:‖ω‖=1)(hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=ω*z^d)
    (n:ℕ){x:ℂ→ℂ}(hxd:DifferentiableOn ℂ x (ball 0 1))
    (hxi:InjOn x (ball 0 1))(hx:MapsTo x (ball 0 1) V)
    (hAvoid:∀s∈ball (0:ℂ) 1,∀l:ℕ,x s≠F^[l] 0)
    {y₀:ℂ}(hy:F^[n] y₀=x 0)(hyU:∀j<n,F^[j] y₀∈U):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1)∧InjOn g (ball 0 1)∧g 0=y₀∧
      (∀s∈ball (0:ℂ) 1,F^[n] (g s)=x s)∧
      (∀s∈ball (0:ℂ) 1,∀j<n,F^[j] (g s)∈U):=by
  obtain ⟨g,hg,hg0,hgEq,hgPath⟩:=actual_proper_return_root_disk hd hUV hMap A B hω hPower n hxd hx hAvoid hy hyU
  refine ⟨g,hg,fun a ha b hb he=>hxi ha hb ?_,hg0,hgEq,hgPath⟩
  rw[←hgEq a ha,←hgEq b hb,he]

end GeneralMultibrot.ActualPrimitiveProperReturnInverseDisks

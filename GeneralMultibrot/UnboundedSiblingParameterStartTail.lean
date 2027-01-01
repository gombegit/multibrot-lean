/- Actual parameter-side start and tail for the same literal sibling rays.
No quadratic specific digit or multiplier chart continuation at the
center is used. -/
module
public import GeneralMultibrot.UnboundedSibling19Model
public import GeneralMultibrot.ParamRayConnector
public import GeneralMultibrot.SatelliteChains
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks Entry)
open ParamRays (Full Par Wk Lem2 rayPt rayG coord)
open SatelliteChains (At UU)
open ActualSibling19 (Sb)
open UnboundedSiblingAnglesGeneral
open ElementarySchottkyConsequences
open ActualParamRayExterior
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

theorem actual_start_gam (hC:0<C){𝓒:Set (Sat C Λ)}(hE:Entry 𝓒)
    {C₂ C₀ RT:ℝ}(hC₂:1≤C₂)(hC₀:0<C₀)(hRT:0<RT):
    ∃ k₀:ℕ,∃ K₀:ℝ,1≤K₀∧∀ X:Full C Λ,X.sat∈𝓒→k₀≤X.k→
      ∀ Φ:ℂ→ℂ,∀ A B:ℤ,A<B→(B:ℝ)-A<(Deg.d:ℝ)^X.n-1→
      ∀ α β:ℝ,theta Deg.d X.n A=α→∀ a:ℂ,Par X Φ α β→Wk X Φ α β a→
      ∀ s:ℝ,Lem2 X s C₂ C₀ RT→∀ q:ℕ,2≤q→K₀*X.U≤q→
        ∃ τ:ℂ,At RT q (coord X.Y.ψ) (rayPt Φ X.n (gam Deg.d X.n A B q q)) (q-4) τ∧‖τ‖≤K₀*X.U:=by
  obtain ⟨k₀,K₀,hK₀,H⟩:=Full.ray_start (ActualRealVisitLimit.actual_real_visit_law hC schottky) hC schottky hE hC₂ hC₀ hRT
  refine ⟨k₀,K₀,hK₀,?_⟩
  intro X hX hk Φ A B hAB hB α β hα a hP hW s hL q hq hKq
  have hd0:0<(Deg.d:ℝ):=by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  obtain ⟨g1,g2,_⟩:=gam_bounds Deg.hd X.Y.n_pos hAB hB hq (by omega:1≤q) le_rfl
  rw [hα] at g1 g2
  apply H X hX hk Φ α β a hP hW s hL q hKq _ (sub_pos.1 g1)
  refine g2.trans_le (le_of_eq ?_)
  rw [Real.rpow_neg hd0.le,one_div,←Real.rpow_natCast]
  congr 2
  push_cast [Nat.cast_sub (by omega:1≤q)]
  ring

theorem actual_tail_gam (hC:0<C){𝓒:Set (Sat C Λ)}(hE:Entry 𝓒):
    ∃ k₀:ℕ,∃ K₀:ℝ,1≤K₀∧∀ X:Full C Λ,X.sat∈𝓒→k₀≤X.k→
      ∀ Φ:ℂ→ℂ,∀ α β γ:ℝ,∀ a:ℂ,Par X Φ α β→Wk X Φ α β a→γ=α∨γ=β→
      ∀ n q:ℕ,X.n=n*q→0<q→∀ d:ℝ,K₀*X.U*q≤d→
        ∃ w:ℂ,‖w‖≤(π+1/4)/⌊d/q/2⌋₊∧rayPt Φ n γ d=X.Y.ψ (exp w):=by
  have hReal:=ActualRealVisitLimit.actual_real_visit_law (C:=C) (Λ:=Λ) hC schottky
  obtain ⟨k₁,K₁,hK₁,h1⟩:=Full.prop_17_12 hReal hC schottky hE
  obtain ⟨k₂,K₂,hK₂,h2⟩:=Full.prop_17_11_ab hReal hC schottky hE (δ:=1/4) (by norm_num)
  refine ⟨max k₁ k₂,max K₁ K₂,hK₁.trans (le_max_left _ _),?_⟩
  intro X hX hk Φ γ₀ γ₁ γ a P Wa hγ n q hn hq d hd
  have hU:0≤X.U:=by linarith [X.one_le]
  have hq0:0<(q:ℝ):=by exact_mod_cast hq
  have hd':max K₁ K₂*X.U≤d/q:=by rwa [le_div_iff₀ hq0]
  have m1:=(mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hU).trans hd'
  have m2:=(mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hU).trans hd'
  have h3:=(h1 X hX ((le_max_left _ _).trans hk) Φ γ₀ γ₁ a P Wa).1 _ m1
  have e:∀ x,rayPt Φ X.n x (d/q)=rayPt Φ n x d:=fun x=>by
    rw [rayPt,rayPt,hn];congr 2;push_cast;field_simp
  rw [e,e] at h3
  rcases hγ with rfl|rfl
  · exact ⟨X.vp true (d/q),(h2 X hX ((le_max_right _ _).trans hk) _ m2 true _ rfl).2.2.2.1,h3.1.symm⟩
  · exact ⟨X.vp false (d/q),(h2 X hX ((le_max_right _ _).trans hk) _ m2 false _ rfl).2.2.2.1,h3.2.symm⟩

/-- Actual exterior points in the reciprocal-log chart satisfy both
side inequalities. The upper one is the genuine parent-component
inclusion, the lower one follows from the physical child disk. -/
theorem actual_im_tau {X:Full C Λ}{Φ:ℂ→ℂ}{α β:ℝ}{a:ℂ}
    (P:Par X Φ α β)(W:Wk X Φ α β a)
    {s C₂ C₀ RT:ℝ}(hRT:0<RT)(H:Lem2 X s C₂ C₀ RT)
    {q:ℕ}{γ d:ℝ}{τ:ℂ}(h:At RT q (coord X.Y.ψ) (rayPt Φ X.n γ) d τ):
    0≤τ.im∧τ.im≤C₀:=by
  have hd0:0<(Deg.d:ℝ):=by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  have hOut:rayPt Φ X.n γ d∉multibrotSet Deg.d:=
    ParamRays.rayG_notMem P.ext _ (Real.rpow_pos_of_pos hd0 _)
  have hTpos:0<‖(q:ℂ)+τ‖:=hRT.trans h.1
  have hlow:0≤τ.im:=by
    by_contra! hh
    have hRe:(2*π*I/((q:ℂ)+τ)).re<0:=by
      rw [ParamRays.re_v,add_im,natCast_im,zero_add]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hh) (by positivity)
    have hk:exp (2*π*I/((q:ℂ)+τ))∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_exp,Real.exp_lt_one_iff];exact hRe
    exact hOut (h.2.symm ▸ W.sub ⟨_,hk,rfl⟩)
  refine ⟨hlow,?_⟩
  by_contra! hh
  have hIm:C₀<((q:ℂ)+τ).im:=by simpa using hh
  exact hOut (h.2.symm ▸ H.up _ h.1 hIm)

end GeneralMultibrot.ActualSibling21

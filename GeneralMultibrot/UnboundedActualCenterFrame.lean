/-
Private GeneralMultibrot research development.
Source §6 center frame adapter: only genuine normalized puncture
charts, physical basin embeddings, based inverse arm rescaling,
primitive cyclic order and actual near-return derivative are input.
All radial/horoball/height/area fields are derived from actual theory.
-/
module
public import GeneralMultibrot.UnboundedActualCenterAreaStep
public import GeneralMultibrot.UnboundedActualCuspHoro
public import GeneralMultibrot.UnboundedCenterRatioDataBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualCenterFrame
open UnboundedCuspTheory (Univ CuspChart CuspDegree)
open UnboundedActualCuspReturn UnboundedActualCuspCorrection UnboundedActualCuspPeriod
open UnboundedActualCenterArea UnboundedActualCenterAreaStep UnboundedCenterAreaDegree UnboundedCenterAreaPiece
open UnboundedActualCuspHoro UnboundedCenterGeometry
open UnboundedCenterGeometry.Data (per_congr)
open UnboundedActualArmCusp (tReal exp_imaginary_time)
open Function.Periodic (qParam)
set_option maxHeartbeats 2500000
variable [Deg : CuspDegree]

/-- The finite genuine center configuration after selecting physical
based cusp coordinates. All analytic estimates of Center.Data are
outputs below, not assumptions here. -/
structure Frame (C : ℝ) where
  k : ℕ
  nm : ℕ
  ν : ℤ
  ν' : ℤ
  ζ : ℂ
  S : Finset ℂ
  w : ℤ→ℂ
  P : ℤ→ℂ→ℂ
  F : ℤ→ℂ→ℂ
  pe : ℤ→ℂ→ℂ
  η : ℤ→ℂ
  ξ : ℤ→ℂ
  y : ℤ→ℝ
  τ : ℤ→ℂ→ℂ
  I : ℤ→ℕ→ℂ→ℂ
  e : ℤ→ℕ→ℕ
  t : ℤ→ℤ→ℝ
  two_le : 2≤k
  nm_pos : 0<nm
  prim : IsPrimitiveRoot ζ k
  inv : (k:ℤ)∣ν*ν'-1
  card_S : S.card=k*nm
  S_conn : IsPreconnected ((S:Set ℂ)ᶜ)
  w_mem : ∀ i,w i∈(S:Set ℂ)
  w_ne : ∀ i j,¬ ((k*nm:ℕ):ℤ)∣j-i→w j≠w i
  P_univ : ∀ i,Univ ((S:Set ℂ)ᶜ) (P i)
  P_per : ∀ i,P (i+nm)=P i
  pe_chart : ∀ i,CuspChart (S:Set ℂ) (w i) (pe i)
  η_norm : ∀ i,‖η i‖=1
  ξ_norm : ∀ i,‖ξ i‖=1
  y_pos : ∀ i,0<y i
  η_per : ∀ i,η (i+(k*nm:ℕ))=η i
  y_per : ∀ i,y (i+(k*nm:ℕ))=y i
  τ_per : ∀ i,τ (i+(k*nm:ℕ))=τ i
  cusp_identity : ∀ i z,z∈U→P i (cay (η i) (y i) z)=pe i (ξ i*Complex.exp (K*z))
  τ_diff : ∀ i,DifferentiableOn ℂ (τ i) (ball 0 1)
  τ_im : ∀ i t,t∈ball (0:ℂ) 1→0≤(τ i t).im
  whole_arm : ∀ i z,z∈U→P i (cay (η i) (y i) (φ (τ i) z))=F i (qParam 1 z)
  F_diff : ∀ i,DifferentiableOn ℂ (F i) (ball 0 1)
  F_inj : ∀ i,InjOn (F i) (ball 0 1)
  F_zero : ∀ i,F i 0=w i
  F_ne : ∀ i j,∀ z∈ball (0:ℂ) 1,z≠0 → F i z≠w j
  F_dis : ∀ i<k*nm,∀ j<k*nm,i≠j→Disjoint (F (i:ℕ) '' ball 0 1) (F (j:ℕ) '' ball 0 1)
  I_diff : ∀ i m,DifferentiableOn ℂ (I i m) (ball 0 1)
  I_maps : ∀ i m,MapsTo (I i m) (ball 0 1) (ball 0 1)
  I_per : ∀ i,I (i+nm)=I i
  I_zero : ∀ i m,I i m 0=0
  I_id : ∀ i,∀ z∈ball (0:ℂ) 1,I i 0 z=z
  I_comp : ∀ (i : ℤ) (a b : ℕ),∀ z∈ball (0:ℂ) 1,I (i-a) b (I i a z)=I i (a+b) z
  e_pos : ∀ i m,0<e i m
  e_mul : ∀ i m,m≤k*nm→e i m*e (i-m) (k*nm-m)=Deg.d
  e_n : ∀ i,e i (k*nm)=Deg.d
  arm_shift : ∀ i m,m≤k*nm→∀ s : ℝ,0<s→
    I i m (pt (η i) (y i) (τ i) (e i m*s:ℝ))=
      pt (η (i-m)) (y (i-m)) (τ (i-m)) s
  der : ∀ i,‖deriv (I i nm) 0-ζ‖≤C/k^2
  der_k : ∀ i,1/(C*k)≤1-‖deriv (I i nm) 0‖^k
  t_eq : ∀ i r : ℤ,η (i+r*(ν'*nm))=Complex.exp (t i r*Complex.I)
  t_mono : ∀ i,StrictMono (t i)
  t_per : ∀ i r : ℤ,t i (r+k)=t i r+2*Real.pi

namespace Frame
variable {C : ℝ} (F : Frame C)
abbrev n : ℕ := F.k*F.nm
abbrev h : ℤ := F.ν'*F.nm
lemma n_pos : 0<F.n := Nat.mul_pos (by have := F.two_le;omega) F.nm_pos
lemma n_two : 2≤F.n := by
  have h1 : 1≤F.nm := F.nm_pos
  exact F.two_le.trans (by simpa using Nat.mul_le_mul_left F.k h1)
lemma k_pos : 0<(F.k:ℝ) := Nat.cast_pos.2 (by have := F.two_le;omega)
lemma n_ntriv : (F.S:Set ℂ).Nontrivial := by
  rw [Finset.nontrivial_coe,←Finset.one_lt_card_iff_nontrivial,F.card_S]
  change 1<F.n
  exact lt_of_lt_of_le (by norm_num : (1:ℕ)<2) F.n_two
lemma P_h (i r : ℤ) : F.P (i+r*F.h)=F.P i :=
  per_congr F.P_per (i:=i) (j:=i+r*F.h) ⟨r*F.ν',by unfold h;ring⟩
lemma ndvd_shift (i r : ℤ) (hr : 0<r) (hrk : r<F.k) : ¬ (F.n:ℤ)∣i+r*F.h-i := by
  intro hh
  have hnm : (F.nm:ℤ)≠0 := Nat.cast_ne_zero.2 F.nm_pos.ne'
  have h2 : (F.k:ℤ)∣r*F.ν' := by
    apply Int.dvd_of_mul_dvd_mul_right hnm
    convert hh using 1 <;> push_cast <;> simp only [h] <;> ring
  have h3 : (F.k:ℤ)∣r := by
    have h4 := dvd_sub (h2.mul_right F.ν) (F.inv.mul_right r)
    convert h4 using 1
    ring
  have := Int.le_of_dvd hr h3
  omega
lemma full_eta (i : ℤ) : F.η (i-F.n)=F.η i :=
  per_congr F.η_per (i:=i) (j:=i-F.n) ⟨-1,by ring⟩
lemma full_y (i : ℤ) : F.y (i-F.n)=F.y i :=
  per_congr F.y_per (i:=i) (j:=i-F.n) ⟨-1,by ring⟩
lemma full_tau (i : ℤ) : F.τ (i-F.n)=F.τ i :=
  per_congr F.τ_per (i:=i) (j:=i-F.n) ⟨-1,by ring⟩

lemma full_arm_shift (i : ℤ) (s : ℝ) (hs : 0<s) :
    F.I i F.n (pt (F.η i) (F.y i) (F.τ i) s)=pt (F.η i) (F.y i) (F.τ i) (s/Deg.d) := by
  have hdR : 0<(Deg.d:ℝ) := by have := Deg.hd;positivity
  have hh := F.arm_shift i F.n le_rfl (s/Deg.d) (div_pos hs hdR)
  rw [F.e_n,show (Deg.d:ℝ)*(s/Deg.d)=s by field_simp [hdR.ne'],F.full_eta,F.full_y,F.full_tau] at hh
  exact hh

def x (i : ℤ) : ℂ := pt (F.η i) (F.y i) (F.τ i) s₀
def ℓ (i : ℤ) (j : ℕ) : ℝ := ell (d:=Deg.d) (F.τ i) (F.τ_im i) j

lemma x_phys (i : ℤ) : F.P i (F.x i)=F.F i (1/2) := by
  have hs := s₀_pos
  have hh := F.whole_arm i (Complex.I*s₀) (imag_mem hs)
  unfold x pt
  rw [φ_imag] at hh
  have hq : qParam 1 (Complex.I*(s₀:ℝ))=tReal s₀ := by
    unfold qParam
    push_cast
    rw [div_one,exp_imaginary_time]
  rw [hq,tReal_s₀] at hh
  rw [tReal_s₀]
  exact hh

lemma area_bound (J : ℕ) : ∑ i∈Finset.range F.n,∑ j∈Finset.range J,(F.ℓ i j)^2≤
      ((Deg.d-1:ℕ):ℝ)^2*(16*Real.pi*pieceConstant)*F.n := by
  have hS : IsOpen ((F.S:Set ℂ)ᶜ) := F.S.finite_toSet.isClosed.isOpen_compl
  exact actual_based_center_area Deg.hd F.card_S F.n_two hS F.S_conn
    (P:=fun i=>F.P i) (F:=fun i=>F.F i) (τ:=fun i=>F.τ i) (η:=fun i=>F.η i) (y:=fun i=>F.y i)
    (fun i=>F.P_univ i) (fun i=>F.η_norm i) (fun i=>F.y_pos i)
    (fun i=>F.τ_diff i) (fun i=>F.τ_im i) (fun i=>F.whole_arm i)
    (fun i=>F.F_inj i) F.F_dis J

end Frame

/-- All source quantitative fields from the actual normalized frame;
the constant depends on C and fixed d only. -/
theorem data_of_frame {C : ℝ} (hC : 1≤C) :
    ∃ C' : ℝ,C≤C' ∧ ∀ F : Frame C,∃ (D : Data C') (A : CuspData D),
      D.k=F.k ∧ D.nm=F.nm ∧ D.ν=F.ν ∧ D.ν'=F.ν' ∧ D.I=F.I ∧
      D.η=F.η ∧ D.y=F.y ∧ A.τ=F.τ ∧ D.x=F.x ∧ D.ℓ=F.ℓ := by
  obtain ⟨CH,hCH,hH⟩ := actual_horoball_spacing
  let CA : ℝ := ((Deg.d-1:ℕ):ℝ)^2*(16*Real.pi*pieceConstant)
  let C' := max C (max CH CA)
  have hCC : C≤C' := le_max_left _ _
  have hCHC : CH≤C' := (le_max_left _ _).trans (le_max_right _ _)
  have hCAC : CA≤C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C',hCC,fun F=>?_⟩
  have hk := F.k_pos
  have hRad : ∀ i m,m≤F.n→UnboundedCenterPick.Radial (F.I i m) (F.η i) (F.η (i-m)) ((F.e i m:ℝ)*F.y (i-m)/F.y i) := by
    intro i m hm
    obtain ⟨H,_,_,_,_,hRad⟩ := actual_based_inverse_cusp_data (F.e_pos i m)
      (F.η_norm i) (F.η_norm (i-m)) (F.y_pos i) (F.y_pos (i-m))
      (F.I_diff i m) (F.I_maps i m) (F.τ_diff i) (F.τ_diff (i-m)) (F.τ_im i) (F.τ_im (i-m))
      (F.arm_shift i m hm)
    exact hRad
  have hFull : ∀ i,∃ H : ℂ→ℂ,DifferentiableOn ℂ H (ball 0 1) ∧
      (∀ t∈ball (0:ℂ) 1,0≤(H t).im) ∧
      (∀ z∈U,F.I i F.n (cay (F.η i) (F.y i) z)=
        cay (F.η i) (F.y i) (z/(Deg.d:ℂ)+H (qParam Deg.d z))) ∧
      (∀ s : ℝ,0<s→F.τ i (tReal s)=F.τ i (tReal (Deg.d*s))/(Deg.d:ℂ)+
        H (qParam Deg.d (Complex.I*(Deg.d*s:ℝ)+F.τ i (tReal (Deg.d*s))))) := by
    intro i
    have hd0 : 0<Deg.d := by have := Deg.hd;omega
    have hh := actual_based_inverse_cusp_data hd0 (F.η_norm i) (F.η_norm i)
      (F.y_pos i) (F.y_pos i) (F.I_diff i F.n) (F.I_maps i F.n)
      (F.τ_diff i) (F.τ_diff i) (F.τ_im i) (F.τ_im i) (fun s hs=>by
        have he := F.arm_shift i F.n le_rfl s hs
        rwa [F.e_n,F.full_eta,F.full_y,F.full_tau] at he)
    obtain ⟨H,hHd,hHi,hHe,hτe,_⟩ := hh
    exact ⟨H,hHd,hHi,hHe,hτe⟩
  choose H hHd hHi hHe hτe using hFull
  have hStep := fun i=>actual_arm_step Deg.hd (F.η_norm i) (F.y_pos i) (F.τ_im i) (F.full_arm_shift i)
  let D : Data C' :=
    { k:=F.k,nm:=F.nm,ν:=F.ν,ν':=F.ν',ζ:=F.ζ,I:=F.I,η:=F.η,y:=F.y,
      e:=fun i m=>F.e i m,t:=F.t,x:=F.x,ℓ:=F.ℓ,two_le:=F.two_le,nm_pos:=F.nm_pos,prim:=F.prim,inv:=F.inv
      I_per:=F.I_per,η_per:=F.η_per,y_per:=F.y_per,diff:=F.I_diff
      maps:=fun i m z hz=>mem_ball_zero_iff.1 (F.I_maps i m (mem_ball_zero_iff.2 hz))
      zero:=F.I_zero,I_zero:=fun i z hz=>F.I_id i z (mem_ball_zero_iff.2 hz)
      comp:=fun i a b z hz=>F.I_comp i a b z (mem_ball_zero_iff.2 hz)
      der:=fun i=>(F.der i).trans (div_le_div_of_nonneg_right hCC (sq_nonneg _))
      der_k:=fun i=>(one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hCC hk.le)).trans (F.der_k i)
      norm_η:=F.η_norm,y_pos:=F.y_pos,radial:=hRad
      one_le_e:=fun i m=>by exact_mod_cast (F.e_pos i m)
      e_mul:=fun i m hm=>by exact_mod_cast F.e_mul i m hm
      e_n:=fun i=>by exact_mod_cast F.e_n i
      t_eq:=F.t_eq,t_mono:=F.t_mono,t_per:=F.t_per
      horo:=fun i r hr hrk=>by
        let j := i+r*F.h
        have hne := (F.w_ne i j (F.ndvd_shift i r hr hrk)).symm
        have hh := hH (F.S:Set ℂ) F.S.finite_toSet F.n_ntriv (F.w i) (F.w_mem i)
          (F.w j) (F.w_mem j) hne (F.P i) (F.pe i) (F.pe j) (F.pe_chart i) (F.pe_chart j)
          (F.η i) (F.η j) (F.ξ i) (F.ξ j) (F.y i) (F.y j) (F.η_norm i) (F.η_norm j)
          (F.ξ_norm i) (F.ξ_norm j) (F.y_pos i) (F.y_pos j) (F.cusp_identity i)
          (fun z hz=>by rw [←F.P_h i r];exact F.cusp_identity j z hz)
        exact hh.trans (mul_le_mul_of_nonneg_right hCHC (sq_nonneg _))
      norm_x:=fun i=>(hStep i).1
      step:=fun i j=>(hStep i).2.1 j
      ℓ_nonneg:=fun i j=>dist_nonneg
      area:=fun J=>(F.area_bound J).trans (mul_le_mul_of_nonneg_right hCAC (Nat.cast_nonneg _)) }
  let A : CuspData D :=
    { h₁:=H,h₁_diff:=hHd,h₁_im:=fun i z hz=>hHi i z (mem_ball_zero_iff.2 hz)
      I_cay:=fun i z hz=>by
        have hh := hHe i z hz
        change _=cay (F.η i) (F.y i) (z/(Deg.d:ℂ)+H i (Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*z)))
        rw [show Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*z)=qParam Deg.d z by unfold qParam;push_cast;ring]
        exact hh
      τ:=F.τ,τ_diff:=F.τ_diff,τ_im:=fun i z hz=>F.τ_im i z (mem_ball_zero_iff.2 hz)
      τ_step:=fun i s hs=>by
        have hdR : 0<(Deg.d:ℝ) := by have := Deg.hd;positivity
        have hh := hτe i (s/Deg.d) (div_pos hs hdR)
        rw [show (Deg.d:ℝ)*(s/Deg.d)=s by field_simp [hdR.ne']] at hh
        have h1 : tReal (s/Deg.d)=Complex.exp (-((2*Real.pi/(Deg.d:ℝ))*s:ℝ)) := by unfold tReal;congr 1;push_cast;ring
        have h2 : qParam (Deg.d:ℝ) (Complex.I*s+F.τ i (tReal s))=
          Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*(Complex.I*s+F.τ i (Complex.exp (-(2*Real.pi*s:ℝ))))) := by
          unfold qParam tReal
          congr 1
          push_cast
          ring
        rw [h1,h2] at hh
        simpa [tReal] using hh
      x_eq:=fun i=>(hStep i).2.2 }
  exact ⟨D,A,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.UnboundedActualCenterFrame

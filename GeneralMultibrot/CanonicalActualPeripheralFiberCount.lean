/-
Private general-degree Multibrot. Exact physical fiber count of the
actual selected periodic source collar over every sufficiently low
target point. The positive lifted deck integer e is its actual sheet
multiplicity, not a symbolic count or global cycle factor.
-/
module
public import GeneralMultibrot.CanonicalPeripheralInverseEnd

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

theorem actual_peripheral_lift_int_shift {h : ℝ} {T : ℂ→ℂ} {e : ℤ}
    (Tp : ∀ z∈S h,T (z+1)=T z+e) :
    ∀ z∈S h,∀ n:ℤ,T (z+n)=T z+(n:ℂ)*e := by
  intro z hz n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := Tp (z+n) (CanonicalIdeal.add_mem hz n)
    push_cast at ih h ⊢
    rw [show z+((n:ℂ)+1)=z+(n:ℂ)+1 by ring,h,ih]
    ring
  | pred n ih =>
    have h := Tp (z+(-n-1:ℤ)) (CanonicalIdeal.add_mem hz (-n-1))
    push_cast at ih h ⊢
    rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring,ih] at h
    linear_combination -h

/-- The exact inverse deck rule of the true lift equivalence. -/
theorem actual_peripheral_reverse_deck {h k : ℝ} {T R : ℂ→ℂ} {e : ℤ}
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e) :
    ∀ z∈S k,R (z+e)=R z+1 := by
  intro z hz
  have hz' := CanonicalIdeal.add_mem hz e
  have hRz := Rm hz
  have hRz' : R z+1∈S h := by simpa using CanonicalIdeal.add_mem hRz 1
  have heq : T (R (z+e))=T (R z+1) := by rw [hTR _ hz',Tp _ hRz,hTR _ hz]
  have he := congrArg R heq
  simpa only [hRT _ (Rm hz'),hRT _ hRz'] using he

/-- Local degree = exact number of genuine physical low-collar
preimages. Every source point in the low collar occurs once, all
distinct choices are exhausted by one fundamental e-fold turn. -/
theorem actual_peripheral_deck_eq_physical_fiber {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q F T R : ℂ→ℂ} {h k : ℝ} {e : ℤ} (he : 0<e)
    (A : AF Y N P h) (B : AF Y' N' Q k)
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Te : ∀ z∈S h,Q (T z)=F (P z)) (Re : ∀ z∈S k,F (P (R z))=Q z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε) :
    ∀ τ₀>0,∃ τ>0,τ<h∧τ<τ₀∧∃ δ>0,∀ w∈S k,w.im<δ→
      {v : ℂ|v∈P '' S τ∧F v=Q w}.ncard=e.toNat := by
  intro τ₀ hτ₀
  obtain ⟨ε,hε,hP⟩ := A.inj
  obtain ⟨r,hr,hQ⟩ := B.inj
  obtain ⟨s,hs,hTlow⟩ := Tlow r hr
  let τ := min τ₀ (min ε (min s h))/2
  have hτmin : 0<min τ₀ (min ε (min s h)) := lt_min hτ₀ (lt_min hε (lt_min hs A.h_pos))
  have hτ : 0<τ := half_pos hτmin
  have hτ0 : τ<τ₀ := (half_lt_self hτmin).trans_le (min_le_left _ _)
  have hτP : τ<ε := (half_lt_self hτmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτs : τ<s := (half_lt_self hτmin).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτh : τ<h := (half_lt_self hτmin).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  obtain ⟨δ,hδ,hRlow⟩ := Rlow τ hτ
  refine ⟨τ,hτ,hτh,hτ0,min δ r,lt_min hδ hr,?_⟩
  intro w hw hwn
  let z : Fin e.toNat→ℂ := fun i=>R (w+(i.val:ℂ))
  let v : Fin e.toNat→ℂ := fun i=>P (z i)
  have hwi (i : Fin e.toNat) : w+(i.val:ℂ)∈S k := by simpa [S] using hw
  have hzi (i : Fin e.toNat) : z i∈S τ := ⟨(Rm (hwi i)).1,
    hRlow _ (hwi i) (by simpa using hwn.trans_le (min_le_left δ r))⟩
  have hVz (i : Fin e.toNat) : F (v i)=Q w := by
    dsimp [v,z]
    rw [Re _ (hwi i)]
    simpa using B.per hw (i.val:ℤ)
  have hTi (i : Fin e.toNat) : T (z i)=w+(i.val:ℂ) := hTR _ (hwi i)
  have hInt := actual_peripheral_lift_int_shift Tp
  have hvI : Injective v := by
    intro i j heq
    obtain ⟨n,hn⟩ := hP (z i) (hτsub (hzi i)) (z j) (hτsub (hzi j))
      ((hzi i).2.trans hτP) ((hzi j).2.trans hτP) heq
    have hTE := congrArg T hn
    rw [hTi j,hInt _ (hτsub (hzi i)) n,hTi i] at hTE
    have hE := congrArg Complex.re hTE
    simp [Complex.mul_re] at hE
    have hE' : (j.val:ℤ)=(i.val:ℤ)+n*e := by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) from by linarith)
    have hi0 : (0:ℤ) ≤ (i.val:ℤ) := by omega
    have hj0 : (0:ℤ) ≤ (j.val:ℤ) := by omega
    have hi : (i.val:ℤ)<e := by omega
    have hj : (j.val:ℤ)<e := by omega
    have hM := congrArg (fun m : ℤ=>m%e) hE'
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hM
    exact Fin.ext (by omega)
  have hvFull : range v={y : ℂ|y∈P '' S τ∧F y=Q w} := by
    ext y;constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨z i,hzi i,rfl⟩,hVz i⟩
    · rintro ⟨⟨u,hu,huP⟩,hFy⟩
      have hU : u∈S h := hτsub hu
      have hQe : Q w=Q (T u) := by rw [Te _ hU,huP,hFy]
      have hUlow : (T u).im<r := hTlow _ hU (hu.2.trans hτs)
      obtain ⟨n,hn⟩ := hQ w hw (T u) (Tm hU) (hwn.trans_le (min_le_right _ _)) hUlow hQe
      have hmod0 : 0≤n%e := Int.emod_nonneg _ he.ne'
      have hmode : n%e<e := Int.emod_lt_of_pos _ he
      let i : Fin e.toNat := ⟨(n%e).toNat,by omega⟩
      let l : ℤ := n/e
      have hIndex : (i.val:ℤ)+l*e=n := by
        dsimp [i,l]
        rw [Int.toNat_of_nonneg hmod0]
        exact Int.emod_add_ediv_mul n e
      have hShift : z i+(l:ℂ)∈S h := CanonicalIdeal.add_mem (hτsub (hzi i)) l
      have hLift : T u=T (z i+(l:ℂ)) := by
        rw [hn,hInt _ (hτsub (hzi i)) l,hTi i]
        have hC := congrArg (fun n : ℤ=>(n:ℂ)) hIndex
        push_cast at hC
        linear_combination -hC
      have hPhys := congrArg R hLift
      rw [hRT _ hU,hRT _ hShift] at hPhys
      refine ⟨i,?_⟩
      rw [←huP,hPhys,A.per (hτsub (hzi i)) l]
  rw [←hvFull,Set.ncard_range_of_injective hvI]
  simp

end GeneralMultibrot.CanonicalFullContinuum

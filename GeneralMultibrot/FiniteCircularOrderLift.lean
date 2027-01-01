/-
Exact integer lift of a finite sorted subset of [0,1). This generic
ordered enumeration is used for actual periodic ray orbits without
prior knowledge of the rotation numerator.
-/
module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Set Function
noncomputable section
namespace GeneralMultibrot.FiniteCircularOrderLift
set_option maxHeartbeats 1200000

def deckSet (S:Finset ℝ):Set ℝ:={x|∃ y∈S,∃k:ℤ,x=y+k}

noncomputable def liftSorted (q:ℕ) (B:ℕ→ℝ) (m:ℤ):ℝ :=
  B ((m%(q:ℤ)).toNat)+(m/(q:ℤ):ℤ)

theorem liftSorted_period {q:ℕ} (hq:0<q) (B:ℕ→ℝ) (m k:ℤ) :
    liftSorted q B (m+k*(q:ℤ))=liftSorted q B m+k := by
  have hqZ:(q:ℤ)≠0:=by exact_mod_cast hq.ne'
  rw [liftSorted,liftSorted,Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ hqZ]
  push_cast
  ring

theorem liftSorted_nat {q j:ℕ} (B:ℕ→ℝ) (hj:j<q) :
    liftSorted q B j=B j := by
  have hjZ:(j:ℤ)<(q:ℤ):=by exact_mod_cast hj
  rw [liftSorted,Int.emod_eq_of_lt (by positivity) hjZ,Int.ediv_eq_zero_of_lt (by positivity) hjZ]
  simp

/-- A genuinely finite angular set in a single turn admits its
complete strictly increasing, integer-periodic lift. -/
theorem exists_sorted_deck_lift (S:Finset ℝ) {q:ℕ} (hq:0<q) (hCard:S.card=q)
    (hBound:∀x∈S,x∈Ico (0:ℝ) 1) :
    ∃ θ:ℤ→ℝ,StrictMono θ ∧
      (∀j k:ℤ,θ (j+k*(q:ℤ))=θ j+k) ∧ range θ=deckSet S := by
  classical
  let E:=S.orderEmbOfFin hCard
  let B:ℕ→ℝ:=fun j=>if hj:j<q then E ⟨j,hj⟩ else 0
  have hBM (j:ℕ) (hj:j<q): B j∈S := by simp only [B,hj,dite_true];exact S.orderEmbOfFin_mem hCard ⟨j,hj⟩
  have hBB (j:ℕ) (hj:j<q): B j∈Ico (0:ℝ) 1 := hBound _ (hBM j hj)
  have hMonoB(i j:ℕ)(hij:i<j)(hj:j<q):B i<B j := by
    simp only [B,lt_trans hij hj,hj,dite_true]
    exact E.strictMono hij
  let θ:=liftSorted q B
  have hPer(j k:ℤ):θ (j+k*(q:ℤ))=θ j+k := liftSorted_period hq B j k
  have hNat(j:ℕ)(hj:j<q):θ j=B j := liftSorted_nat B hj
  have hqZ:0<(q:ℤ):=by exact_mod_cast hq
  have hMono:StrictMono θ := by
    apply strictMono_int_of_lt_succ
    intro m
    obtain ⟨j,hj⟩:∃ j:ℕ,(j:ℤ)=m%(q:ℤ):=
      ⟨(m%(q:ℤ)).toNat,Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')⟩
    have hjq:j<q:=by
      have h:=Int.emod_lt_of_pos m hqZ
      rw [←hj] at h
      exact_mod_cast h
    let k:=m/(q:ℤ)
    have hm:m=(j:ℤ)+k*(q:ℤ):=by
      rw [hj]
      have h:=Int.emod_add_mul_ediv m (q:ℤ)
      dsimp [k]
      linarith [mul_comm (q:ℤ) (m/(q:ℤ))]
    rw [hm,show (j:ℤ)+k*(q:ℤ)+1=((j:ℤ)+1)+k*(q:ℤ) by ring,hPer,hPer,hNat _ hjq]
    by_cases hnext:j+1<q
    · rw [show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast;ring,hNat _ hnext]
      linarith [hMonoB j (j+1) (by omega) hnext]
    · have he:j+1=q:=by omega
      have he':(j:ℤ)+1=(0:ℤ)+1*(q:ℤ):=by
        have h:((j+1:ℕ):ℤ)=(q:ℤ):=by exact_mod_cast he
        simpa using h
      rw [he',hPer,show (0:ℤ)=((0:ℕ):ℤ) by simp,hNat 0 hq]
      push_cast
      linarith [(hBB j hjq).2,(hBB 0 hq).1]
  refine ⟨θ,hMono,hPer,?_⟩
  ext x
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨j,hj⟩:∃ j:ℕ,(j:ℤ)=m%(q:ℤ):=
      ⟨(m%(q:ℤ)).toNat,Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')⟩
    have hjq:j<q:=by
      have h:=Int.emod_lt_of_pos m hqZ
      rw [←hj] at h
      exact_mod_cast h
    have hm:m=(j:ℤ)+(m/(q:ℤ))*(q:ℤ):=by
      rw [hj]
      have h:=Int.emod_add_mul_ediv m (q:ℤ)
      linarith [mul_comm (q:ℤ) (m/(q:ℤ))]
    exact ⟨B j,hBM j hjq,m/(q:ℤ),(congrArg θ hm).trans (by rw [hPer,hNat _ hjq])⟩
  · rintro ⟨y,hy,k,rfl⟩
    have hR:range E=(S:Set ℝ):=Finset.range_orderEmbOfFin S hCard
    obtain ⟨j,hj⟩:=(show y∈range E from hR.symm ▸ hy)
    refine ⟨(j.val:ℤ)+k*(q:ℤ),?_⟩
    rw [hPer,hNat _ j.isLt]
    simp only [B,j.isLt,dite_true]
    exact congrArg (fun x:ℝ=>x+(k:ℝ)) hj

/-- Strictly increasing integer map of deck degree one has an exactly
constant step, hence is a translation. No presumed rotation number. -/
theorem int_lift_is_translation {q:ℕ} (hq:0<q) {J:ℤ→ℤ}
    (hMono:StrictMono J) (hPer:∀j:ℤ,J (j+(q:ℤ))=J j+q) :
    ∀j:ℤ,J j=j+J 0 := by
  have hInc:∀(j:ℤ)(m:ℕ),J j+m≤J (j+m) := by
    intro j m
    induction m with
    | zero=>simp
    | succ m ih=>
      have hstep:=hMono (show j+(m:ℤ)<j+((m+1:ℕ):ℤ) by omega)
      omega
  have hStep(j:ℤ):J (j+1)=J j+1 := by
    have h1:=hMono (show j<j+1 by omega)
    have h2:=hInc (j+1) (q-1)
    rw [show j+1+((q-1:ℕ):ℤ)=j+(q:ℤ) by omega,hPer] at h2
    omega
  intro j
  induction j using Int.induction_on with
  | zero=>simp
  | succ j ih=>rw [hStep];omega
  | pred j ih=>
    have he:=hStep (-(j:ℤ)-1)
    rw [show -(j:ℤ)-1+1=-(j:ℤ) by omega,ih] at he
    omega

end GeneralMultibrot.FiniteCircularOrderLift

/- Exact positive cyclic enumeration from a monotone integer sector
index and a primitive rational rotation. No geometric assumption
is hidden in the arithmetic. -/
module
public import GeneralMultibrot.ActualArcOrderCore
@[expose] public section
open Set Function
namespace GeneralMultibrot.FiniteOrbitIndexOrdering
set_option maxHeartbeats 1000000

/-- An actual finite orbit of primitive rotation, considered in its
integer angular lift, is enumerated uniquely by sector index. -/
theorem exists_ordered_sector_enumeration {k:ℕ} (hk:0<k) {ν ν':ℤ}
    (hInv:(k:ℤ)∣ν*ν'-1)
    {Θ:Set ℝ} {A:ℕ→ℝ} {J:ℝ→ℤ}
    (hΘ:∀x,x∈Θ↔∃ j<k,∃ b:ℤ,x=A j+b)
    (hJm:MonotoneOn J Θ)
    (hJshift:∀x∈Θ,∀b:ℤ,J (x+b)=J x+k*b)
    (hJorb:∀j<k,(k:ℤ)∣J (A j)-(J (A 0)+ν*j)):
    ∃ θ:ℤ→ℝ,StrictMono θ ∧ (∀r,θ r∈Θ ∧ J (θ r)=r) ∧
      (∀r,θ (r+k)=θ r+1) ∧
      (∀x∈Θ,θ (J x)=x):=by
  have hkZ:0<(k:ℤ):=by exact_mod_cast hk
  have hA:∀j<k,A j∈Θ:=fun j hj=>(hΘ _).2 ⟨j,hj,0,by simp⟩
  have hShift:∀x∈Θ,∀b:ℤ,x+b∈Θ:=by
    intro x hx b
    obtain ⟨j,hj,c,hx⟩:=(hΘ x).1 hx
    exact (hΘ _).2 ⟨j,hj,c+b,by push_cast;rw [hx];ring⟩
  have hInj:InjOn J Θ:=by
    intro x hx y hy hxy
    obtain ⟨j,hj,b,hx'⟩:=(hΘ x).1 hx
    obtain ⟨l,hl,c,hy'⟩:=(hΘ y).1 hy
    have h1:=hJshift _ (hA j hj) b
    have h2:=hJshift _ (hA l hl) c
    rw [←hx'] at h1
    rw [←hy'] at h2
    obtain ⟨u,hu⟩:=hJorb j hj
    obtain ⟨v,hv⟩:=hJorb l hl
    have hDiv:(k:ℤ)∣ν*((j:ℤ)-l):=by
      refine ⟨v+c-u-b,?_⟩
      linear_combination h2-h1+hxy+hv-hu
    obtain ⟨w,hw⟩:=hDiv
    obtain ⟨a,ha⟩:=hInv
    have hDiv' : (k:ℤ)∣(j:ℤ)-l:=by
      refine ⟨w*ν'-a*((j:ℤ)-l),?_⟩
      linear_combination ν'*hw-((j:ℤ)-l)*ha
    obtain ⟨v',hv'⟩:=hDiv'
    have hv0:v'=0:=by
      rcases lt_trichotomy v' 0 with h|h|h
      · have h1:v'≤-1:=by omega
        have h2:(k:ℤ)*v'≤-(k:ℤ):=by nlinarith
        omega
      · exact h
      · have h1:1≤v':=by omega
        have h2:(k:ℤ)≤(k:ℤ)*v':=by nlinarith
        omega
    rw [hv0,mul_zero] at hv'
    have hjl:j=l:=by omega
    subst l
    have hbc:b=c:=by
      have h':(k:ℤ)*(b-c)=0:=by linear_combination -h1+h2+hxy
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hkZ.ne')
    rw [hx',hy',hbc]
  have hSurj:∀r:ℤ,∃x∈Θ,J x=r:=by
    intro r
    let v:ℤ:=(r-J (A 0))*ν'
    let j:ℕ:=(v%k).toNat
    have hjZ:(j:ℤ)=v%k:=Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne')
    have hj:j<k:=by have h:=Int.emod_lt_of_pos v hkZ;omega
    have hJ:=hJorb j hj
    have hV:(k:ℤ)∣ν*(j:ℤ)-(r-J (A 0)):=by
      obtain ⟨a,ha⟩:=hInv
      refine ⟨a*(r-J (A 0))-ν*(v/k),?_⟩
      rw [hjZ,Int.emod_def]
      dsimp [v]
      linear_combination (r-J (A 0))*ha
    have hR:(k:ℤ)∣r-J (A j):=by
      convert dvd_neg.mpr (dvd_add hJ hV) using 1
      ring
    obtain ⟨b,hb⟩:=hR
    refine ⟨A j+b,hShift _ (hA j hj) b,?_⟩
    rw [hJshift _ (hA j hj)]
    omega
  choose θ hθ hθJ using hSurj
  refine ⟨θ,?_,fun r=>⟨hθ r,hθJ r⟩,?_,?_⟩
  · intro r s hrs
    by_contra! h
    have hJ:=hJm (hθ s) (hθ r) h
    rw [hθJ,hθJ] at hJ
    omega
  · intro r
    have he:θ (r+(k:ℤ))=θ r+((1:ℤ):ℝ):=by
      apply hInj (hθ _) (hShift _ (hθ r) 1)
      rw [hθJ]
      have h:=hJshift _ (hθ r) 1
      simpa [hθJ] using h.symm
    simpa using he
  · intro x hx
    exact hInj (hθ _) hx (hθJ _)

end GeneralMultibrot.FiniteOrbitIndexOrdering

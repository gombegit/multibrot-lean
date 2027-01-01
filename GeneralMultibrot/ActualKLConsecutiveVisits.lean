/-
Select genuine consecutive visit times in a finite actual
critical orbit window. The selection is by the actual induced
clock; all resulting subwindow counts are exact.
-/
module
public import GeneralMultibrot.ActualKLRelativeGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLRelativeTravelTimes
namespace GeneralMultibrot.ActualKLConsecutiveVisits
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable

theorem actual_select_consecutive_visits {d:ℕ} {c:ℂ} {B:Set ℂ}
    {a b m:ℕ} (hab:a ≤ b) (hA:criticalOrbit d c a∈B)
    (hCount:m ≤ visits d c B (criticalOrbit d c a) (b-a)):
    ∃ell:ℕ→ℕ,ell 0=a∧
      (∀j ≤ m,a ≤ ell j∧ell j ≤ b∧criticalOrbit d c (ell j)∈B)∧
      (∀j < m,ell j < ell (j+1))∧
      (∀j < m,∀i:ℕ,ell j < i→i < ell (j+1)→criticalOrbit d c i∉B)∧
      (∀i j:ℕ,i ≤ j→j ≤ m→
        visits d c B (criticalOrbit d c (ell i)) (ell j-ell i)=j-i):=by
  classical
  let f:=criticalIter d c
  let g:=visits d c B (criticalOrbit d c a)
  have hg0:g 0=0:=rfl
  have hgMono:Monotone g:=visits_mono _ _ _ _
  have hgStep(u:ℕ):g (u+1)=g u+(if criticalOrbit d c (a+u+1)∈B then 1 else 0):=by
    dsimp [g]
    rw [visits]
    have he:f^[u+1] (criticalOrbit d c a)=criticalOrbit d c (a+u+1):=by
      change f^[u+1] (f^[a] 0)=f^[a+u+1] 0
      rw [←iterate_add_apply,show u+1+a=a+u+1 by omega]
    rw [he]
  have hgLe(u:ℕ):g (u+1) ≤ g u+1:=by
    rw [hgStep]
    split_ifs <;> omega
  let E(k:ℕ):Prop:=∃u:ℕ,u ≤ b-a∧k ≤ g u
  let tau(k:ℕ):ℕ:=if h:E k then Nat.find h else 0
  have hEx(k:ℕ)(hk:k ≤ m):E k:=⟨b-a,le_rfl,hk.trans hCount⟩
  have hTau(k:ℕ)(hk:k ≤ m):tau k ≤ b-a∧k ≤ g (tau k):=by
    unfold tau
    rw [dif_pos (hEx k hk)]
    exact Nat.find_spec (show ∃u:ℕ,u≤b-a∧k≤g u from hEx k hk)
  have hTauMin(k:ℕ)(hk:k ≤ m)(u:ℕ)(hu:u ≤ b-a)(hg:k ≤ g u):tau k ≤ u:=by
    unfold tau
    rw [dif_pos (hEx k hk)]
    exact Nat.find_min' _ ⟨hu,hg⟩
  have ht0:tau 0=0:=by
    have e:=hTauMin 0 (Nat.zero_le _) 0 (Nat.zero_le _) (Nat.zero_le _)
    omega
  have hExact(k:ℕ)(hk:k ≤ m):g (tau k)=k:=by
    have hh:=hTau k hk
    by_cases h0:tau k=0
    · rw [h0,hg0] at hh ⊢
      omega
    · let u:=tau k-1
      have he:u+1=tau k:=by dsimp [u];omega
      have hlt:u < tau k:=by dsimp [u];omega
      have hNot:g u < k:=by
        by_contra! h
        exact (not_le_of_gt hlt) (hTauMin k hk u (by omega) h)
      have hStep:=hgLe u
      rw [he] at hStep
      omega
  let ell(k:ℕ):ℕ:=a+tau k
  have hEll0:ell 0=a:=by dsimp [ell];rw [ht0,Nat.add_zero]
  have hHit(k:ℕ)(hk:k ≤ m):criticalOrbit d c (ell k)∈B:=by
    by_cases hk0:k=0
    · rwa [hk0,hEll0]
    · have hTau0:0 < tau k:=by
        by_contra! h
        have he:tau k=0:=by omega
        have hh:=hExact k hk
        rw [he,hg0] at hh
        omega
      let u:=tau k-1
      have he:u+1=tau k:=by dsimp [u];omega
      have hlt:u < tau k:=by dsimp [u];omega
      have hG:g u < k:=by
        by_contra! h
        exact (not_le_of_gt hlt) (hTauMin k hk u (by have:=(hTau k hk).1;omega) h)
      have hstep:=hgStep u
      rw [he,show a+u+1=ell k by dsimp [ell];omega] at hstep
      by_contra h
      rw [if_neg h,Nat.add_zero] at hstep
      have hE:=hExact k hk
      omega
  have hMono(i j:ℕ)(hij:i ≤ j)(hj:j ≤ m):tau i ≤ tau j:=
    hTauMin i (hij.trans hj) (tau j) (hTau j hj).1 (hij.trans (hTau j hj).2)
  have hInc(j:ℕ)(hj:j < m):tau j < tau (j+1):=by
    apply lt_of_le_of_ne (hMono j (j+1) (by omega) (by omega))
    intro he
    have h1:=hExact j hj.le
    have h2:=hExact (j+1) (by omega)
    rw [he,h2] at h1
    omega
  refine ⟨ell,hEll0,fun j hj=>⟨by dsimp [ell];omega,by
    dsimp [ell];have:=(hTau j hj).1;omega,hHit j hj⟩,?_,?_,?_⟩
  · intro j hj
    dsimp [ell]
    have:=hInc j hj
    omega
  · intro j hj i hi hlt hEvent
    let u:=i-a-1
    have hUJ:tau j ≤ u:=by dsimp [u,ell] at *;omega
    have hUi:i=a+u+1:=by dsimp [u,ell] at *;omega
    have hG:j ≤ g u:=(hTau j hj.le).2.trans (hgMono hUJ)
    have hstep:=hgStep u
    rw [←hUi,if_pos hEvent] at hstep
    have hMin:tau (j+1) ≤ u+1:=hTauMin (j+1) (by omega) (u+1)
      (by dsimp [u,ell] at *;have:=(hTau (j+1) (by omega)).1;omega) (by omega)
    dsimp [ell,u] at *
    omega
  · intro i j hij hj
    have hTauLe:=hMono i j hij hj
    have hSum:=visits_add d c B (criticalOrbit d c a) (tau i) (tau j-tau i)
    have hOrb:f^[tau i] (criticalOrbit d c a)=criticalOrbit d c (ell i):=by
      change f^[tau i] (f^[a] 0)=f^[ell i] 0
      rw [←iterate_add_apply,show tau i+a=ell i by dsimp [ell];omega]
    have hEq:ell j-ell i=tau j-tau i:=by dsimp [ell];omega
    change g (tau i+(tau j-tau i))=g (tau i)+
      visits d c B (f^[tau i] (criticalOrbit d c a)) (tau j-tau i) at hSum
    rw [Nat.add_sub_of_le hTauLe,hOrb,hExact i (hij.trans hj),hExact j hj,←hEq] at hSum
    omega

end GeneralMultibrot.ActualKLConsecutiveVisits

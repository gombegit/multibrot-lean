/- Exact finite nonabelian loop class with two real exterior
prefixes and the same selected disk arms. Ordered cap classes
can be inserted between these prefixes, preserving the
proper-end parametrization rather than identifying winding
numbers. -/
module
public import GeneralMultibrot.ActualB13FiniteCapChains
@[expose] public section
noncomputable section
open Set Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

theorem FullPath.compOn {V O:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}{F:ℂ→ℂ}
    (G:FullPath V a b g)(hF:ContinuousOn F V)(hM:MapsTo F V O):
    FullPath O (F a) (F b) (F∘g):=
  ⟨hF.comp G.1 G.2.1,hM.comp G.2.1,congrArg F G.2.2.1,congrArg F G.2.2.2⟩

theorem FullPath.asLanded {V:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}(G:FullPath V a b g):
    LandedPath V a b g:=⟨G.1,G.2.1.mono_left landed_sub,G.2.2⟩

theorem actual_landed_concat_assoc {O:Set ℂ}{a b c d:ℂ}{f g h:ℝ→ℂ}
    (F:FullPath O a b f)(G:FullPath O b c g)(H:LandedPath O c d h):
    Lnd O (join (join f g) h) (join f (join g h)):=by
  let J:=join f (join g h)
  let ρ:=fun t:ℝ=>2*t-max 0 (t-1/4)-(1/2)*max 0 (t-1/2)
  have hρc:Continuous ρ:=by dsimp[ρ];fun_prop
  have hρ₁(t:ℝ)(ht:t≤1/4):ρ t=2*t:=by
    dsimp[ρ]
    rw[max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  have hρ₂(t:ℝ)(hL:1/4≤t)(hR:t≤1/2):ρ t=t+1/4:=by
    dsimp[ρ]
    rw[max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  have hρ₃(t:ℝ)(ht:1/2≤t):ρ t=t/2+1/2:=by
    dsimp[ρ]
    rw[max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have hρm:MapsTo ρ I₁ I₁:=by
    intro t ht
    by_cases e:t≤1/4
    · rw[hρ₁ _ e];exact ⟨by linarith[ht.1],by linarith⟩
    by_cases e':t≤1/2
    · rw[hρ₂ _ (le_of_not_ge e) e'];exact ⟨by linarith[ht.1],by linarith⟩
    · rw[hρ₃ _ (le_of_not_ge e')];exact ⟨by linarith[ht.1],by linarith[ht.2]⟩
  have hρm₀:MapsTo ρ I₀ I₀:=by
    intro t ht
    refine ⟨(hρm (landed_sub ht)).1,?_⟩
    by_cases e:t≤1/4
    · rw[hρ₁ _ e];linarith
    by_cases e':t≤1/2
    · rw[hρ₂ _ (le_of_not_ge e) e'];linarith
    · rw[hρ₃ _ (le_of_not_ge e')];linarith[ht.2]
  have hρ0:ρ 0=0:=by rw[hρ₁ _ (by norm_num)];ring
  have hρ1:ρ 1=1:=by rw[hρ₃ _ (by norm_num)];ring
  have hJ:LandedPath O (J 0) (J 1) J:=
    (F.refl_class.cat (G.refl_class.cat (Lnd.refl H.1 H.2.1) (G.2.2.2.trans H.2.2.1.symm))
      (F.2.2.2.trans ((join_zero _ _).trans G.2.2.1).symm)).left_path
  have hR:=Lnd.reparam hJ.1 hJ.2.1 hρc.continuousOn continuous_id.continuousOn
    hρm (mapsTo_id _) hρm₀ (mapsTo_id _) hρ0 hρ1
  refine hR.congr ?_ (fun _ _=>rfl)
  intro t ht
  change J (ρ t)=join (join f g) h t
  by_cases e:t≤1/4
  · rw[hρ₁ _ e]
    have e1:2*t≤1/2:=by linarith
    have e2:t≤1/2:=by linarith
    simp only[J,join,if_pos e1,if_pos e2]
  by_cases e':t≤1/2
  · rw[hρ₂ _ (le_of_not_ge e) e']
    have a1:¬t+1/4≤1/2:=by linarith
    have a2:2*(t+1/4)-1≤1/2:=by linarith
    have a3:¬2*t≤1/2:=by linarith
    simp only[J,join,if_pos e',if_neg a1,if_pos a2,if_neg a3]
    congr 1 <;> ring
  · rw[hρ₃ _ (le_of_not_ge e')]
    have a1:¬t/2+1/2≤1/2:=by linarith
    have a2:¬2*(t/2+1/2)-1≤1/2:=by linarith
    simp only[J,join,if_neg e',if_neg a1,if_neg a2]
    congr 1 <;> ring

theorem actual_reverse_join_eq {f g:ℝ→ℂ}(he:f 1=g 0):
    reversePath (join f g)=join (reversePath g) (reversePath f):=by
  funext t
  rcases lt_trichotomy t (1/2) with ht|ht|ht
  · have h1:t≤1/2:=ht.le
    have h2:¬1-t≤1/2:=by linarith
    simp only[reversePath,join,if_pos h1,if_neg h2]
    congr 1 <;> ring
  · rw[ht]
    norm_num[reversePath,join,he]
  · have h1:¬t≤1/2:=not_le.2 ht
    have h2:1-t≤1/2:=by linarith
    simp only[reversePath,join,if_pos h2,if_neg h1]
    congr 1 <;> ring

/-- The two true outer ray arms of a bush, each followed by its
actual normalized-disk arm to one common physical mark, differ
by the literal selected ordered cap chain with the original
in/out ray pieces. This produces the exact nonabelian w-class. -/
theorem actual_outer_ray_arms_loop_class {O:Set ℂ}{Φ:ℂ→ℂ}
    {n:ℕ}(x:ℕ→ℂ)(g:ℕ→ℝ→ℂ){w z₁ z₂:ℂ}{α β r s:ℝ→ℂ}
    (hΦ:ContinuousOn Φ 𝔻)(hMap:MapsTo Φ 𝔻 O)
    (hx:x 0∈𝔻)(hg:∀k<n,FullPath 𝔻 (x k) (x (k+1)) (g k))
    (hα:FullPath 𝔻 (x 0) w α)(hβ:FullPath 𝔻 (x n) w β)
    (hr:FullPath O z₁ (Φ (x 0)) r)(hs:FullPath O z₂ (Φ (x n)) s):
    Lnd O (join (join r (Φ∘α)) (reversePath (join s (Φ∘β))))
      (join r (join (capChain (Φ (x 0)) (fun k=>Φ∘g k) n) (reversePath s))):=by
  have A:=hα.compOn hΦ hMap
  have B:=hβ.compOn hΦ hMap
  have S:=hs.reverse
  have BR:=B.reverse
  rw[actual_reverse_join_eq (hs.2.2.2.trans B.2.2.1.symm)]
  have h₁:=actual_landed_concat_assoc hr A (BR.cat S).asLanded
  have h₂:=actual_landed_concat_assoc A BR S.asLanded
  have h₃:=actual_same_disk_arms_finite_cap_chain x g hΦ hMap hx hg hα hβ
  have hInner: Lnd O (join (Φ∘α) (join (reversePath (Φ∘β)) (reversePath s)))
      (join (capChain (Φ (x 0)) (fun k=>Φ∘g k) n) (reversePath s)):=
    h₂.symm.trans (h₃.cat S.refl_class
      ((join_one _ _).trans (BR.2.2.2.trans S.2.2.1.symm)))
  exact h₁.trans (hr.refl_class.cat hInner
    (hr.2.2.2.trans ((join_zero _ _).trans A.2.2.1).symm))

end GeneralMultibrot.ActualB13LandedPathClass

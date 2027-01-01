/-
Exact consecutive physical marked side in an arbitrary real ordinary
chart.  The marks are the complete true preimage of one fixed mark,
not a selected subset.  It follows directly that every chosen side
has consecutive integer return labels and lies in one fixed anchor
turn, giving two disjoint true same-side return slots.
-/
module
public import GeneralMultibrot.ActualDLAnchoredDoubleSlots

@[expose] public section
open Set Function Complex
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

/-- A complete adjacent mark interval of an actual degree-d circle
return has consecutive return labels and lies in one anchor turn. -/
theorem actual_consecutive_fixed_preimage_side {d:ℕ}{μ:ℝ→ℝ}
    (μm:StrictMono μ)(μs:Surjective μ)(μp:∀x,μ (x+1)=μ x+(d:ℝ))
    {a u v:ℝ}{l:ℤ}(ha:μ a=a+l)(huv:u<v)
    (hu:∃i:ℤ,μ u=a+i)(hv:∃j:ℤ,μ v=a+j)
    (hGap:∀x∈Ioo u v,¬∃j:ℤ,μ x=a+j):
    ∃n i:ℤ,a+n≤u∧v≤a+n+1∧μ u=a+i∧μ v=a+i+1:=by
  obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj⟩:=hv
  have hij:i<j:=by exact_mod_cast (show (i:ℝ)<(j:ℝ) by linarith [μm huv])
  have hji:j=i+1:=by
    by_contra hn
    have hlt:i+1<j:=by omega
    obtain ⟨w,hw⟩:=μs (a+((i+1:ℤ):ℝ))
    have hwu:u<w:=μm.lt_iff_lt.1 (by rw [hi,hw];push_cast;linarith)
    have hltR:((i+1:ℤ):ℝ)<(j:ℝ):=by exact_mod_cast hlt
    have hwv:w<v:=μm.lt_iff_lt.1 (by rw [hw,hj];linarith)
    exact hGap _ ⟨hwu,hwv⟩ ⟨i+1,hw⟩
  let n:ℤ:=⌊u-a⌋
  have hnu:a+(n:ℝ)≤u:=by dsimp [n];linarith [Int.floor_le (u-a)]
  have hun:u<a+(n:ℝ)+1:=by dsimp [n];linarith [Int.lt_floor_add_one (u-a)]
  have hvn:v≤a+(n:ℝ)+1:=by
    by_contra! h
    have hMark:μ (a+(n:ℝ)+1)=a+((l+d*(n+1):ℤ):ℝ):=by
      rw [show a+(n:ℝ)+1=a+((n+1:ℤ):ℝ) by push_cast;ring,actual_real_return_integer_period μp,ha]
      push_cast
      ring
    exact hGap _ ⟨hun,h⟩ ⟨l+d*(n+1),hMark⟩
  exact ⟨n,i,hnu,hvn,hi,by rw [hj,hji];push_cast;ring⟩

/-- The actual complete adjacent mark interval has two exact
ordered subslots; no independent anchor-lift or angle arithmetic
is required. -/
theorem actual_adjacent_mark_two_return_slots {d:ℕ}(hd:2≤d)
    {μ:ℝ→ℝ}(μm:StrictMono μ)(μs:Surjective μ)(μp:∀x,μ (x+1)=μ x+(d:ℝ))
    {a u v:ℝ}{l:ℤ}(ha:μ a=a+l)(huv:u<v)
    (hu:∃i:ℤ,μ u=a+i)(hv:∃j:ℤ,μ v=a+j)
    (hGap:∀x∈Ioo u v,¬∃j:ℤ,μ x=a+j):
    ∃u₁ v₁ u₂ v₂:ℝ,∃j k:ℤ,
      u≤u₁∧u₁<v₁∧v₁≤u₂∧u₂<v₂∧v₂≤v∧
      ¬j≡k [ZMOD (d:ℤ)^2]∧
      (μ^[2]) '' Ioo u₁ v₁=Ioo (u+j) (v+j)∧
      (μ^[2]) '' Ioo u₂ v₂=Ioo (u+k) (v+k):=by
  obtain ⟨n,i,hnu,hvn,hi,hj⟩:=actual_consecutive_fixed_preimage_side μm μs μp ha huv hu hv hGap
  obtain ⟨u₁,v₁,u₂,v₂,j,k,h₁,h₂,h₃,h₄,h₅,_,_,_,_,_,_,hN,hI₁,hI₂⟩:=
    actual_anchored_two_same_side_slots hd μm μs μp ha hnu hvn huv hi hj
  exact ⟨u₁,v₁,u₂,v₂,j,k,h₁,h₂,h₃,h₄,h₅,hN,hI₁,hI₂⟩

end GeneralMultibrot.ActualDLRealAttachment

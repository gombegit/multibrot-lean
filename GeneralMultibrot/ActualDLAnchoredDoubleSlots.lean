/-
Two true ordered same-side intervals for an arbitrary real anchor of
a same-petal ordinary return.  The deck difference is exactly one
before taking residues modulo the literal degree d².  No linear
angular dynamics or prescribed metric width is used.
-/
module
public import GeneralMultibrot.ActualDLLowGermIterates
public import GeneralMultibrot.ActualDLSameSideOrdinaryDegree

@[expose] public section
open Set Function Complex
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- A consecutive side between preimages of one true fixed ordinary
mark in any real translate of that mark's full turn. -/
theorem actual_anchored_two_same_side_slots {d:ℕ}(hd:2≤d)
    {μ:ℝ→ℝ}(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(d:ℝ))
    {a u v:ℝ}{l n i:ℤ}
    (ha:μ a=a+l)(hu:a+n≤u)(hv:v≤a+n+1)(huv:u<v)
    (hU:μ u=a+i)(hV:μ v=a+i+1):
    ∃ u₁ v₁ u₂ v₂:ℝ,∃j k:ℤ,
      u≤u₁∧u₁<v₁∧v₁≤u₂∧u₂<v₂∧v₂≤v∧
      (μ^[2]) u₁=u+j∧(μ^[2]) v₁=v+j∧
      (μ^[2]) u₂=u+k∧(μ^[2]) v₂=v+k∧
      j=l+d*i-n∧k=j+1∧¬j≡k [ZMOD (d:ℤ)^2]∧
      (μ^[2]) '' Ioo u₁ v₁=Ioo (u+j) (v+j)∧
      (μ^[2]) '' Ioo u₂ v₂=Ioo (u+k) (v+k):=by
  let j:ℤ:=l+(d:ℤ)*i-n
  let k:ℤ:=j+1
  let F:=μ^[2]
  have hFm:StrictMono F:=μm.iterate _
  have hFs:Surjective F:=μs.iterate _
  have hFu:F u=a+(n:ℝ)+j:=by
    change μ (μ u)=a+(n:ℝ)+(j:ℝ)
    rw [hU,actual_real_return_integer_period μp,ha]
    dsimp [j];push_cast;ring
  have hFv:F v=a+(n:ℝ)+j+d:=by
    change μ (μ v)=a+(n:ℝ)+(j:ℝ)+(d:ℝ)
    rw [hV,show a+(i:ℝ)+1=a+((i+1:ℤ):ℝ) by push_cast;ring,
      actual_real_return_integer_period μp,ha]
    dsimp [j];push_cast;ring
  obtain ⟨u₁,hu₁⟩:=hFs (u+j)
  obtain ⟨v₁,hv₁⟩:=hFs (v+j)
  obtain ⟨u₂,hu₂⟩:=hFs (u+k)
  obtain ⟨v₂,hv₂⟩:=hFs (v+k)
  have hdR:(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hkR:(k:ℝ)=(j:ℝ)+1:=by dsimp [k];push_cast;rfl
  have hOrd:u≤u₁∧u₁<v₁∧v₁≤u₂∧u₂<v₂∧v₂≤v:=by
    refine ⟨hFm.le_iff_le.1 (by rw [hFu,hu₁];linarith),
      hFm.lt_iff_lt.1 (by rw [hu₁,hv₁];linarith),
      hFm.le_iff_le.1 (by rw [hv₁,hu₂,hkR];linarith),
      hFm.lt_iff_lt.1 (by rw [hu₂,hv₂];linarith),
      hFm.le_iff_le.1 (by rw [hv₂,hFv,hkR];linarith)⟩
  have hN:¬j≡k [ZMOD (d:ℤ)^2]:=by
    intro he
    have he':(d:ℤ)^2∣k-j:=Int.modEq_iff_dvd.1 he
    have hOne:k-j=1:=by dsimp [k];ring
    rw [hOne] at he'
    have hdZ:2≤(d:ℤ):=by exact_mod_cast hd
    have hpos:1<(d:ℤ)^2:=by nlinarith
    exact (not_le_of_gt hpos) (Int.le_of_dvd (by norm_num) he')
  have hImage(a b:ℝ):F '' Ioo a b=Ioo (F a) (F b):=by
    ext w;constructor
    · rintro ⟨x,hx,rfl⟩;exact ⟨hFm hx.1,hFm hx.2⟩
    · intro hw;obtain ⟨x,rfl⟩:=hFs w
      exact ⟨x,⟨hFm.lt_iff_lt.1 hw.1,hFm.lt_iff_lt.1 hw.2⟩,rfl⟩
  exact ⟨u₁,v₁,u₂,v₂,j,k,hOrd.1,hOrd.2.1,hOrd.2.2.1,hOrd.2.2.2.1,hOrd.2.2.2.2,
    hu₁,hv₁,hu₂,hv₂,rfl,rfl,hN,by rw [hImage,hu₁,hv₁],by rw [hImage,hu₂,hv₂]⟩

end GeneralMultibrot.ActualDLRealAttachment

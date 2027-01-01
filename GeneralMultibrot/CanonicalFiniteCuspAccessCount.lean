/-
Private general-degree Multibrot. Finite genuine simple-access
directions at a physical q-petal cusp. The actual consecutive far
wedges are occupied by the continuum, pairwise disjoint, and every
connected punctured petal belongs to only one. This gives the exact
cardinality bound, not a schematic circular side count.
-/
module
public import GeneralMultibrot.CanonicalFarAccessWedges
public import GeneralMultibrot.CanonicalActualRadialSides

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.CanonicalIdeal (phase_mono)

namespace FarAccessArm
def shiftPhase {K : Set ℂ} {φ θ : ℂ→ℂ} {p : ℂ} {H a : ℝ}
    (A : FarAccessArm K φ θ p H a) (n : ℤ) : FarAccessArm K φ θ p H (a+n) :=
  ⟨A.f,A.cont,A.zero,A.out,A.inj,A.phase,A.dir,A.near,
    fun t ht=>by rw [stripExp_period];exact A.far t ht⟩
def shiftOne {K : Set ℂ} {φ θ : ℂ→ℂ} {p : ℂ} {H a : ℝ}
    (A : FarAccessArm K φ θ p H a) : FarAccessArm K φ θ p H (a+1) :=
  ⟨A.f,A.cont,A.zero,A.out,A.inj,A.phase,A.dir,A.near,
    fun t ht=>by rw [←Int.cast_one,stripExp_period];exact A.far t ht⟩
end FarAccessArm

/-- Finite actual access fan cardinality at a q-petal point. Given
genuine completed arms at distinct intrinsic circular directions,
the number of arms cannot exceed the actual connected punctured
petal count. Near tails need not be radial or uniformly accessible. -/
theorem actual_finite_cusp_access_count {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    {m q : ℕ} (hm : 2≤m) {H : ℝ} (hH : 0<H)
    (r : ℕ→ℝ) (hr : ∀ i<m,r i<r (i+1)) (hperiod : r m=r 0+1)
    (A : ∀ i : Fin m,FarAccessArm K φ θ p H (r i))
    (hArms : Pairwise fun i j=>Disjoint ((A i).f '' Ioi 0) ((A j).f '' Ioi 0))
    (hPhase : Injective fun i=>(A i).phase)
    (Q : Fin q→Set ℂ) (hQ : ∀ j,IsPreconnected (Q j))
    (hCover : ⋃ j,Q j=K\{p}) :
    m≤q := by
  classical
  have hm0 : 0<m := by omega
  have hstrict {i j : ℕ} (hi : i<j) (hj : j≤m) : r i<r j :=
    (hr i (hi.trans_le hj)).trans_le (phase_mono hr (i+1) j (Nat.succ_le_of_lt hi) hj)
  let next : Fin m→Fin m := fun i=>if h:(i:ℕ)+1<m then ⟨i+1,h⟩ else ⟨0,hm0⟩
  have hnext_ne (i : Fin m) : i≠next i := by
    intro he
    by_cases hi : (i:ℕ)+1<m
    · have hh : (i:ℕ)=(i:ℕ)+1 := by simpa only [next,dif_pos hi,Fin.val_mk] using congrArg Fin.val he
      omega
    · have hh : (i:ℕ)=0 := by simpa only [next,dif_neg hi,Fin.val_mk] using congrArg Fin.val he
      omega
  have hNext (i : Fin m) : ∃ B : FarAccessArm K φ θ p H (r ((i:ℕ)+1)),
      B.f=(A (next i)).f∧B.phase=(A (next i)).phase := by
    by_cases hi : (i:ℕ)+1<m
    · let j : Fin m := ⟨i+1,hi⟩
      have hn : next i=j := by simp [next,hi,j]
      rw [hn]
      exact ⟨A j,rfl,rfl⟩
    · have he : (i:ℕ)+1=m := by omega
      have hn : next i=⟨0,hm0⟩ := by simp [next,hi]
      rw [he,hperiod,hn]
      exact ⟨(A ⟨0,hm0⟩).shiftOne,rfl,rfl⟩
  let G : Fin m→Set ℂ := fun i=>(A i).f '' Ici 0∪(A (next i)).f '' Ici 0
  let V : Fin m→Set ℂ := fun i=>farAccessWedge φ H (r i) (r ((i:ℕ)+1))
  let X : Fin m→Set ℂ := fun i=>farAccessWedge φ H (r ((i:ℕ)+1)) (r i+1)
  have hW (i : Fin m) : ∃ U W : Set ℂ,IsOpen U∧IsOpen W∧IsPreconnected U∧IsPreconnected W∧Disjoint U W
      ∧U∪W=(G i)ᶜ∧V i⊆U∧X i⊆W∧(U∩K).Nonempty∧(W∩K).Nonempty := by
    obtain ⟨B,hB,hBphase⟩ := hNext i
    -- The wrap pair at the last index still has angular span strictly
    -- less than one, since m≥2 and phases are strictly ordered.
    have ht : r ((i:ℕ)+1)<r i+1 := by
      by_cases hi : (i:ℕ)+1<m
      · have h₁ := hstrict hi le_rfl
        have h₂ := phase_mono hr 0 i (Nat.zero_le _) i.isLt.le
        rw [hperiod] at h₁;linarith
      · have he : (i:ℕ)+1=m := by omega
        have hi0 : 0<(i:ℕ) := by omega
        have hh := hstrict hi0 i.isLt.le
        rw [he,hperiod];linarith
    have hDis : Disjoint ((A i).f '' Ioi 0) (B.f '' Ioi 0) := by rw [hB];exact hArms (hnext_ne i)
    have hP : (A i).phase≠B.phase := by rw [hBphase];exact fun e=>hnext_ne i (hPhase e)
    obtain ⟨U,W,hUo,hWo,hUc,hWc,hDis',hFull,hEU,hEW,hKu,hKw⟩ :=
      actual_far_access_pair_wedges E hK hp hH (hr i i.isLt) ht (A i) B hDis hP
    rw [hB] at hFull
    exact ⟨U,W,hUo,hWo,hUc,hWc,hDis',hFull,hEU,hEW,hKu,hKw⟩
  choose U W hUW using hW
  have hUo i : IsOpen (U i) := (hUW i).1
  have hWo i : IsOpen (W i) := (hUW i).2.1
  have hUc i : IsPreconnected (U i) := (hUW i).2.2.1
  have hWc i : IsPreconnected (W i) := (hUW i).2.2.2.1
  have hDis i : Disjoint (U i) (W i) := (hUW i).2.2.2.2.1
  have hFull i : U i∪W i=(G i)ᶜ := (hUW i).2.2.2.2.2.1
  have hVU i : V i⊆U i := (hUW i).2.2.2.2.2.2.1
  have hXW i : X i⊆W i := (hUW i).2.2.2.2.2.2.2.1
  have hKu i : (U i∩K).Nonempty := (hUW i).2.2.2.2.2.2.2.2.1
  have hpG (i : Fin m) : p∈G i := Or.inl ⟨0,le_rfl,(A i).zero⟩
  have hArmW (i k : Fin m) (hki : k≠i) (hkn : k≠next i) : (A k).f '' Ioi 0⊆W i := by
    have hRef : (A k).f (H+1)∈X i := by
      rw [(A k).far _ (by linarith)]
      rcases lt_or_gt_of_ne hki with h|h
      · have hki' : (k:ℕ)<(i:ℕ) := h
        have hL := hstrict hki' i.isLt.le
        have hR : r ((i:ℕ)+1)<r k+1 := by
          by_cases hi : (i:ℕ)+1<m
          · have h₁ := hstrict hi le_rfl
            have h₂ := phase_mono hr 0 k (Nat.zero_le _) k.isLt.le
            rw [hperiod] at h₁;linarith
          · have he : (i:ℕ)+1=m := by omega
            have hk0 : 0<(k:ℕ) := by
              by_contra! h0
              have hkn' : next i=⟨0,hm0⟩ := by simp [next,hi]
              apply hkn
              rw [hkn'];apply Fin.ext;change (k:ℕ)=0;omega
            have h₂ := hstrict hk0 k.isLt.le
            rw [he,hperiod];linarith
        refine ⟨(H+1,r k+1),⟨by change H<H+1;linarith,⟨hR,by linarith⟩⟩,?_⟩
        change φ (stripExp (H+1,r k+1))=φ (stripExp (H+1,r k))
        rw [←Int.cast_one,stripExp_period]
      · have hik : (i:ℕ)<(k:ℕ) := h
        have hikk : (i:ℕ)+1<(k:ℕ) := by
          by_contra! hh
          have he : (k:ℕ)=(i:ℕ)+1 := by omega
          have hi : (i:ℕ)+1<m := by omega
          apply hkn
          apply Fin.ext
          simp [next,hi,he]
        have hl := hstrict hikk k.isLt.le
        have hu := hstrict k.isLt le_rfl
        have hi := phase_mono hr 0 i (Nat.zero_le _) i.isLt.le
        rw [hperiod] at hu
        exact ⟨(H+1,r k),⟨by change H<H+1;linarith,⟨hl,by linarith⟩⟩,rfl⟩
    have hG' : (A k).f '' Ioi 0⊆(G i)ᶜ := by
      rintro z ⟨t,ht,rfl⟩ hz
      rcases hz with ⟨s,hs,he⟩|⟨s,hs,he⟩
      · rcases hs.eq_or_lt with hs|hs
        · subst s;exact (A k).out t ht (by rw [←he,(A i).zero];exact hp)
        · exact disjoint_left.mp (hArms hki) ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
      · rcases hs.eq_or_lt with hs|hs
        · subst s;exact (A k).out t ht (by rw [←he,(A (next i)).zero];exact hp)
        · exact disjoint_left.mp (hArms hkn) ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    exact (isPreconnected_Ioi.image _ (A k).cont.continuousOn).subset_left_of_subset_union
      (hWo i) (hUo i) (hDis i).symm
      (by rw [union_comm,hFull];exact hG')
      ⟨(A k).f (H+1),⟨H+1,by change 0<H+1;linarith,rfl⟩,hXW i hRef⟩
  have hUavoid (i k : Fin m) : Disjoint (U i) ((A k).f '' Ici 0) := by
    rw [disjoint_left]
    rintro z hz ⟨t,ht,rfl⟩
    have hzo : (A k).f t∉G i := by change (A k).f t∈(G i)ᶜ;rw [←hFull i];exact Or.inl hz
    rcases ht.eq_or_lt with ht|ht
    · subst t;rw [(A k).zero] at hzo;exact hzo (hpG i)
    by_cases he : k=i
    · subst k;exact hzo (Or.inl ⟨t,ht.le,rfl⟩)
    by_cases he' : k=next i
    · subst k;exact hzo (Or.inr ⟨t,ht.le,rfl⟩)
    exact disjoint_left.mp (hDis i) hz (hArmW i k he he' ⟨t,ht,rfl⟩)
  have hVtoX (i j : Fin m) (hne : i≠j) : V i⊆X j := by
    rintro z ⟨u,hu,rfl⟩
    rcases lt_or_gt_of_ne hne with h|h
    · have hL := phase_mono hr (i+1) j (Nat.succ_le_of_lt h) j.isLt.le
      have hR := phase_mono hr (j+1) m (Nat.succ_le_of_lt j.isLt) le_rfl
      have h0 := phase_mono hr 0 i (Nat.zero_le _) i.isLt.le
      rw [hperiod] at hR
      refine ⟨(u.1,u.2+1),⟨hu.1,⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩⟩,?_⟩
      change φ (stripExp (u.1,u.2+1))=φ (stripExp u)
      rw [←Int.cast_one,stripExp_period]
    · have hL := phase_mono hr (j+1) i (Nat.succ_le_of_lt h) i.isLt.le
      have hR := phase_mono hr (i+1) m (Nat.succ_le_of_lt i.isLt) le_rfl
      have h0 := phase_mono hr 0 j (Nat.zero_le _) j.isLt.le
      rw [hperiod] at hR
      exact ⟨u,⟨hu.1,⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩⟩,rfl⟩
  have hUdis (i j : Fin m) (hne : i≠j) : Disjoint (U i) (U j) := by
    have hG' : U i⊆(G j)ᶜ := fun z hz hj=>hj.elim
      (fun ha=>disjoint_left.mp (hUavoid i j) hz ha)
      (fun hb=>disjoint_left.mp (hUavoid i (next j)) hz hb)
    have hz : φ (stripExp (H+1,(r i+r ((i:ℕ)+1))/2))∈V i :=
      ⟨(H+1,(r i+r ((i:ℕ)+1))/2),⟨by change H<H+1;linarith,⟨by linarith [hr i i.isLt],by linarith [hr i i.isLt]⟩⟩,rfl⟩
    have hSub : U i⊆W j := (hUc i).subset_left_of_subset_union (hWo j) (hUo j)
      (hDis j).symm (by rw [union_comm,hFull];exact hG') ⟨_,hVU i hz,hXW j (hVtoX i j hne hz)⟩
    exact (hDis j).symm.mono_left hSub
  have hPick (i : Fin m) : ∃ j : Fin q, (Q j∩U i).Nonempty := by
    obtain ⟨z,hzU,hzK⟩ := hKu i
    have hne : z≠p := by
      intro he
      subst z
      have hh : p∈(G i)ᶜ := by rw [←hFull i];exact Or.inl hzU
      exact hh (hpG i)
    have hz : z∈⋃ j,Q j := hCover.symm ▸ (show z∈K\{p} from ⟨hzK,hne⟩)
    obtain ⟨j,hzj⟩ := mem_iUnion.mp hz
    exact ⟨j,⟨z,hzj,hzU⟩⟩
  choose f hf using hPick
  have hfi : Injective f := by
    intro i j he
    by_contra hne
    have hQsub : Q (f i)⊆(G i)ᶜ := by
      intro z hz hzG
      have hzK : z∈K\{p} := hCover ▸ (mem_iUnion.mpr ⟨f i,hz⟩ : z∈⋃ j,Q j)
      rcases hzG with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · rcases ht.eq_or_lt with h|h
        · subst t;exact hzK.2 ((A i).zero.symm ▸ mem_singleton p)
        · exact (A i).out t h hzK.1
      · rcases ht.eq_or_lt with h|h
        · subst t;exact hzK.2 ((A (next i)).zero.symm ▸ mem_singleton p)
        · exact (A (next i)).out t h hzK.1
    have hSub := (hQ (f i)).subset_left_of_subset_union (hUo i) (hWo i)
      (hDis i) ((hFull i).symm ▸ hQsub) (hf i)
    obtain ⟨z,hz,hz'⟩ := hf j
    exact disjoint_left.mp (hUdis i j hne) (hSub (he.symm ▸ hz)) hz'
  simpa using Fintype.card_le_of_injective f hfi

end GeneralMultibrot.CanonicalFullContinuum

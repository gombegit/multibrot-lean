/-
Private general-degree Multibrot AL6.3. Genuine first-last contact
splice with exact selected ideal endpoint predicates. In the zero
essential case both selected fan prefixes start at the unique
coarse tip phase. The splice retains those actual endpoint phases
even across infinitely many trivial physical excursions.
-/
module
public import GeneralMultibrot.CanonicalActualContactGlobalSplice

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 2500000

theorem actual_AL_first_last_splice_preserves_endpoint_predicates {Y : Set ℂ} (hY : IsOpen Y)
    {N : Filter ℂ} {P : ℂ→ℂ} {h e f : ℝ} (A : AF Y N P h)
    {J K : Set ℝ} (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (original : ProperIdealPath h e f J K)
    {p q : ℂ} (physical : Path p q)
    (hPhys : ∀ v∈Ioo (0:I) 1,P (original.path v)=physical v)
    {G D : Set ℂ} (hG : IsClosed G) (hD : IsOpen D) (hGD : G∩Y⊆D)
    (hp : p∉G) (hq : q∉G) (hContact : ∃ v:I,physical v∈G)
    (R₀ R₁:ℂ→Prop)
    (hPrefix : ∀ (s:I) (hs : s∈Ioo (0:I) 1),physical s∈G→
      (∀ v∈Ioo (0:I) s,physical v∉G)→
      ∃ x : ℂ,x.re∈J∧x.im=e∧R₀ x∧∃ η : Path x (original.path s),
        ∀ v:I,0<v→η v∈S h∧P (η v)∈D)
    (hSuffix : ∀ (t:I) (ht : t∈Ioo (0:I) 1),physical t∈G→
      (∀ v∈Ioo t (1:I),physical v∉G)→
      ∃ y : ℂ,y.re∈K∧y.im=f∧R₁ y∧∃ η : Path (original.path t) y,
        ∀ v:I,v<1→η v∈S h∧P (η v)∈D)
    (hGap : ∀ (s t : I) (hs : s∈Ioo (0:I) 1) (ht : t∈Ioo (0:I) 1) (hst : s<t),
      physical s∈G→ physical t∈G→(∀ v∈Ioo s t,physical v∉G)→
      ∃ η : Path
        ((A.maps.restrict:S h→Y) ⟨original.path s,original.interior s hs⟩)
        ((A.maps.restrict:S h→Y) ⟨original.path t,original.interior t ht⟩),
        (∀ v,(η v:ℂ)∈D)∧
        ((actual_strip_subpath original.path hst.le
          (fun v hv=>original.interior v ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩)).map
          (A.actual_cover hY).continuous).Homotopic η) :
    ∃ δ : ProperIdealPath h e f J K,
      R₀ (δ.path 0)∧R₁ (δ.path 1)∧
      (∀ v∈Ioo (0:I) 1,P (δ.path v)∈D)∧
      ∃ H : C(I×I,ℂ),
        (∀ v,H (0,v)=original.path v)∧(∀ v,H (1,v)=δ.path v)∧
        (∀ s,∀ v∈Ioo (0:I) 1,H (s,v)∈S h)∧
        (∀ s,(H (s,0)).re∈J∧(H (s,0)).im=e)∧
        ∀ s,(H (s,1)).re∈K∧(H (s,1)).im=f := by
  let C := physical ⁻¹' G
  have hCc : IsCompact C := (hG.preimage physical.continuous).isCompact
  have hCn : C.Nonempty := hContact
  obtain ⟨s,hs,hsmin⟩ := hCc.exists_isLeast hCn
  obtain ⟨t,ht,htmax⟩ := hCc.exists_isGreatest hCn
  have hst : s≤t := hsmin ht
  have hint {v : I} (hv : v∈C) : v∈Ioo (0:I) 1 := by
    refine ⟨lt_of_le_of_ne (unitInterval.nonneg v) ?_,lt_of_le_of_ne (unitInterval.le_one v) ?_⟩
    · intro e
      have hh : physical v∈G := hv
      rw [←e,physical.source] at hh
      exact hp hh
    · intro e
      have hh : physical v∈G := hv
      rw [e,physical.target] at hh
      exact hq hh
  have hsi := hint hs
  have hti := hint ht
  let a : I→I := Icc.convexComb s t
  have haM : Monotone a := actual_affine_time_monotone hst
  have haI (v : I) : a v∈Icc s t :=
    ⟨Icc.le_convexComb hst v,Icc.convexComb_le hst v⟩
  have haS (v : I) : a v∈Ioo (0:I) 1 :=
    ⟨hsi.1.trans_le (haI v).1,(haI v).2.trans_lt hti.2⟩
  let z : S h := ⟨original.path s,original.interior s hsi⟩
  let w : S h := ⟨original.path t,original.interior t hti⟩
  let γ : Path z w := actual_strip_subpath original.path hst
    (fun v hv=>original.interior v ⟨hsi.1.trans_le hv.1,hv.2.trans_lt hti.2⟩)
  let G' := (Subtype.val:Y→ℂ)⁻¹' G
  let D' := (Subtype.val:Y→ℂ)⁻¹' D
  have hG' : IsClosed G' := hG.preimage continuous_subtype_val
  have hD' : IsOpen D' := hD.preimage continuous_subtype_val
  have hGD' : G'⊆D' := fun z hz=>hGD ⟨hz,z.2⟩
  have hzG : (A.maps.restrict:S h→Y) z∈G' := by change P (original.path s)∈G;rw [hPhys s hsi];exact hs
  have hwG : (A.maps.restrict:S h→Y) w∈G' := by change P (original.path t)∈G;rw [hPhys t hti];exact ht
  have hContactEq (v : I) : (A.maps.restrict:S h→Y) (γ v)∈G'↔physical (a v)∈G := by
    change P (original.path (a v))∈G↔physical (a v)∈G
    rw [hPhys _ (haS v)]
  have hGap' (u v : I) (hu : (A.maps.restrict:S h→Y) (γ u)∈G')
      (hv : (A.maps.restrict:S h→Y) (γ v)∈G') (huv : u<v)
      (hNone : ∀ w∈Ioo u v,(A.maps.restrict:S h→Y) (γ w)∉G') :
      ∃ η : Path ((A.maps.restrict:S h→Y) (γ u)) ((A.maps.restrict:S h→Y) (γ v)),
        (∀ w,η w∈D')∧((γ.subpath u v).map (A.actual_cover hY).continuous).Homotopic η := by
    have huv' : a u<a v := by
      rcases (haM huv.le).eq_or_lt with he|hlt
      · obtain ⟨m,hum,hmv⟩ := exists_between huv
        have hm : a m=a u := le_antisymm ((haM hmv.le).trans he.symm.le) (haM hum.le)
        exact False.elim (hNone m ⟨hum,hmv⟩ ((hContactEq m).mpr (hm.symm ▸ (hContactEq u).mp hu)))
      · exact hlt
    have hNo : ∀ w∈Ioo (a u) (a v),physical w∉G := by
      intro r hr hrG
      have hIm : IsPreconnected (a '' Icc u v) := isPreconnected_Icc.image a (Icc.continuous_convexComb s t).continuousOn
      obtain ⟨m,hm,hmEq⟩ := hIm.ordConnected.out
        (show a u∈a '' Icc u v from ⟨u,⟨le_rfl,huv.le⟩,rfl⟩)
        (show a v∈a '' Icc u v from ⟨v,⟨huv.le,le_rfl⟩,rfl⟩) ⟨hr.1.le,hr.2.le⟩
      have hmI : m∈Ioo u v := ⟨lt_of_le_of_ne hm.1 (fun he=>hr.1.ne (by rwa [←he] at hmEq)),
        lt_of_le_of_ne hm.2 (fun he=>hr.2.ne (by rw [he] at hmEq;exact hmEq.symm))⟩
      exact hNone m hmI ((hContactEq m).mpr (hmEq.symm ▸ hrG))
    obtain ⟨η,hη,hηhom⟩ := hGap (a u) (a v) (haS u) (haS v) huv'
      ((hContactEq u).mp hu) ((hContactEq v).mp hv) hNo
    refine ⟨η,hη,?_⟩
    have hEq :
        γ.subpath u v=
        actual_strip_subpath original.path huv'.le
          (fun w hw=>original.interior w ⟨(haS u).1.trans_le hw.1,hw.2.trans_lt (haS v).2⟩) := by
      apply Path.ext
      funext w
      apply Subtype.ext
      change original.path (Icc.convexComb s t (Icc.convexComb u v w))=
        original.path (Icc.convexComb (Icc.convexComb s t u) (Icc.convexComb s t v) w)
      rw [actual_strip_subpath_affine_assoc]
    exact hEq.symm ▸ hηhom
  obtain ⟨x,hxJ,hxe,hRx,α,hα⟩ := hPrefix s hsi hs (fun v hv hc=>
    hv.2.not_ge (hsmin (show v∈C from hc)))
  obtain ⟨y,hyK,hyf,hRy,β,hβ⟩ := hSuffix t hti ht (fun v hv hc=>
    hv.1.not_ge (htmax (show v∈C from hc)))
  have hα' : ∀ v:I,0<v→∃ hv:α v∈S h,(A.maps.restrict:S h→Y) ⟨α v,hv⟩∈D' :=
    fun v hv=>⟨(hα v hv).1,(hα v hv).2⟩
  have hβ' : ∀ v:I,v<1→∃ hv:β v∈S h,(A.maps.restrict:S h→Y) ⟨β v,hv⟩∈D' :=
    fun v hv=>⟨(hβ v hv).1,(hβ v hv).2⟩
  obtain ⟨μ,hμ⟩ := actual_coarse_fan_junction_replace hY A γ hG' hGD' hD' hzG hwG hGap'
    (JoinedIn.refl (hGD' hzG)) (JoinedIn.refl (hGD' hwG))
  obtain ⟨δ,hδ₀,hδ₁,hδ⟩ := actual_proper_avoiding_splice (p:=A.maps.restrict)
    (D:=D') ⟨hxJ,hxe⟩ ⟨hyK,hyf⟩ α μ β hα' hμ hβ'
  exact ⟨δ,hδ₀.symm ▸ hRx,hδ₁.symm ▸ hRy,fun v hv=>hδ v hv,proper_ideal_slide_homotopy hJ hK original δ⟩

end GeneralMultibrot.CanonicalFullContinuum

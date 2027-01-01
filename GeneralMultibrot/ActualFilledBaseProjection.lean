/-
Private general-degree Multibrot AL6.3. At depth zero only, the
true filled end of a bounded simply connected physical disk minus
one full compact hole has a globally bijective projection. The
proof uses genuine one-hole cyclic fibers, exact sewn exponential
projection, and the original physical cap. No global injectivity
at higher inverse depths is asserted.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Filter Topology Function Complex Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum (single_hole_fibers rotate_to_horizontal rotate_to_vertical)
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
noncomputable section
namespace GeneralMultibrot.ActualFilledEndData
set_option maxHeartbeats 1500000

/-- Genuine depth-zero physical projection is bijective on the
whole filled disk, not only on its original compact cap. -/
theorem actual_filled_base_projection_bijective {V K:Set ℂ}
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKV:K⊆V)
    (A:FilledEnd (V\K) K):BijOn A.Q A.D V:=by
  have hFib:=single_hole_fibers hV hVs hVb hK hKV hKn A.ext A.U
  have hQout:BijOn A.Q (A.D\A.C) (V\K):=by
    refine ⟨A.exterior,?_,?_⟩
    · intro x hx y hy he
      obtain ⟨u,hu,rfl⟩:=A.Jbij.surjOn hx
      obtain ⟨v,hv,rfl⟩:=A.Jbij.surjOn hy
      obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip A.h:=by rwa [annularExp_image]
      obtain ⟨w,hw,rfl⟩:v∈annularExp '' verticalStrip A.h:=by rwa [annularExp_image]
      rw [A.Jproj z hz,A.Jproj w hw] at he
      obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
      have hShift:w=z+((-n:ℤ):ℂ)*I:=by
        push_cast
        linear_combination (-I)*hn+(w-z)*I_sq
      rw [hShift,strip_period_int (fun z _=>annularExp_period z) hz (-n)]
    · intro y hy
      obtain ⟨z,hz,rfl⟩:=A.U.af.surj y hy
      refine ⟨A.J (annularExp (-I*z)),A.Jbij.mapsTo (annularExp_maps (rotate_to_vertical hz)),?_⟩
      rw [A.Jproj _ (rotate_to_vertical hz)]
      congr 1
      linear_combination (-z)*I_sq
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases h:x∈A.C
    · exact hKV (A.Qcap.mapsTo h)
    · exact (hQout.mapsTo ⟨hx,h⟩).1
  · intro x hx y hy he
    by_cases hxC:x∈A.C
    · by_cases hyC:y∈A.C
      · exact A.Qcap.injOn hxC hyC he
      · exact ((hQout.mapsTo ⟨hy,hyC⟩).2 (he ▸ A.Qcap.mapsTo hxC)).elim
    · by_cases hyC:y∈A.C
      · exact ((hQout.mapsTo ⟨hx,hxC⟩).2 (he.symm ▸ A.Qcap.mapsTo hyC)).elim
      · exact hQout.injOn ⟨hx,hxC⟩ ⟨hy,hyC⟩ he
  · intro y hy
    by_cases h:y∈K
    · obtain ⟨x,hx,he⟩:=A.Qcap.surjOn h
      exact ⟨x,A.CD hx,he⟩
    · obtain ⟨x,hx,he⟩:=hQout.surjOn ⟨hy,h⟩
      exact ⟨x,hx.1,he⟩

/-- Global base conformal equivalence and exact inverse of the
genuine physical Q, agreeing with the original chosen cap map H
where the latter's physical cap lies in V. -/
theorem actual_filled_base_biholomorphism {V K:Set ℂ}
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKV:K⊆V)
    (A:FilledEnd (V\K) K):
    ∃ e:OpenPartialHomeomorph ℂ ℂ,e.source=A.D∧e.target=V∧
      (∀z:ℂ,e z=A.Q z)∧DifferentiableOn ℂ e.symm V∧
      (∀z∈A.V,e.symm z=A.H z):=by
  have hBij:=actual_filled_base_projection_bijective hV hVs hVb hK hKn hKV A
  let e:=A.Qdiff.toOpenPartialHomeomorph A.Dopen hBij.injOn
  have heD:e.source=A.D:=A.Qdiff.toOpenPartialHomeomorph_source A.Dopen hBij.injOn
  have heV:e.target=V:=(A.Qdiff.toOpenPartialHomeomorph_target A.Dopen hBij.injOn).trans hBij.image_eq
  have heQ:∀z:ℂ,e z=A.Q z:=A.Qdiff.toOpenPartialHomeomorph_apply A.Dopen hBij.injOn
  have hInv:DifferentiableOn ℂ e.symm V:=by
    rw [←hBij.image_eq]
    exact A.Qdiff.differentiableOn_toOpenPartialHomeomorph_symm A.Dopen hBij.injOn
  refine ⟨e,heD,heV,heQ,hInv,?_⟩
  intro z hz
  have hAD:A.H z∈A.D:=A.HV (mem_image_of_mem _ hz)
  have hQ:A.Q (A.H z)=z:=A.QH hz
  have hzV:z∈V:=hQ ▸ hBij.mapsTo hAD
  exact hBij.injOn (heD ▸ e.map_target (heV.symm ▸ hzV)) hAD
    (by rw [←heQ (e.symm z),e.right_inv (heV.symm ▸ hzV),hQ])

/-- Exact physical pullback of any compactly marked island inside
the original old cap. The equality is valid for all subsets C⊆K. -/
theorem actual_filled_base_cap_preimage {V K:Set ℂ}
    (A:FilledEnd (V\K) K)(hBij:BijOn A.Q A.D V)
    {C:Set ℂ}(hCK:C⊆K):
    A.D∩A.Q⁻¹'C=A.H '' C:=by
  ext z
  constructor
  · rintro ⟨hzD,hzQ⟩
    refine ⟨A.Q z,hzQ,?_⟩
    have hQV:A.Q z∈A.V:=A.KV (hCK hzQ)
    exact hBij.injOn (A.HV (mem_image_of_mem _ hQV)) hzD (A.QH hQV)
  · rintro ⟨y,hy,rfl⟩
    have hy':y∈A.V:=A.KV (hCK hy)
    have hQ:A.Q (A.H y)=y:=A.QH hy'
    exact ⟨A.HV (mem_image_of_mem _ hy'),by change A.Q (A.H y)∈C;rw [hQ];exact hy⟩

/-- Exact global complement equivalence at depth zero, including
arbitrary finite unions of physical fine marked islands. -/
theorem actual_filled_base_complement_bijective {V K:Set ℂ}
    (A:FilledEnd (V\K) K)(hBij:BijOn A.Q A.D V)
    {C:Set ℂ}(hCK:C⊆K):
    BijOn A.Q (A.D\A.H '' C) (V\C):=by
  have hEq:=actual_filled_base_cap_preimage A hBij hCK
  refine ⟨?_,hBij.injOn.mono sdiff_subset,?_⟩
  · intro x hx
    exact ⟨hBij.mapsTo hx.1,fun h=>hx.2 (hEq ▸ ⟨hx.1,h⟩)⟩
  · intro y hy
    obtain ⟨x,hx,he⟩:=hBij.surjOn hy.1
    refine ⟨x,⟨hx,?_⟩,he⟩
    intro h
    have h' : x∈A.D∩A.Q⁻¹'C:=hEq.symm ▸ h
    exact hy.2 (he ▸ h'.2)

end GeneralMultibrot.ActualFilledEndData

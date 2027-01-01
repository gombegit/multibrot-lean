/- Recovery reconstruction: a countable actual rational-window
partition of the same transverse labels yields the full literal
finite contact count and kth sorted height measurably. No global
continuity of the maximal stop height is assumed. -/
module
public import GeneralMultibrot.ActualALCompactContactRegistry
public import GeneralMultibrot.ActualALRawContactRead
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALEscapeWindowRegistry GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.PrimitiveBorelContactCounting
namespace GeneralMultibrot.ActualALContactStrata
set_option maxHeartbeats 3500000

private theorem measurable_congr_pointwise {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f g : X → Y} (hm : Measurable f) (h : ∀ x, f x = g x) : Measurable g :=
  funext h ▸ hm

/-- Exact measurable assembly from a countable measurable label
partition. Each restricted function lives on its actual subtype. -/
theorem actual_measurable_from_strata {X Y N:Type}[MeasurableSpace X][MeasurableSpace Y]
    [MeasurableSpace N][Countable N][MeasurableSingletonClass N]
    (tag:X→N)(htag:Measurable tag)(f:X→Y)
    (h:∀k:N,Measurable (fun z:tag⁻¹'{k}=>f z.val)):
    Measurable f:=by
  intro V hV
  let A(k:N):Set X:=tag⁻¹'{k}
  have hA(k:N):MeasurableSet (A k):=htag (measurableSet_singleton k)
  have he:f⁻¹'V=⋃k:N,(Subtype.val:A k→X) '' ((fun z:A k=>f z.val)⁻¹'V):=by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.2 ⟨tag x,⟨⟨x,rfl⟩,hx,rfl⟩⟩
    · intro hx
      obtain ⟨k,⟨z,hz,rfl⟩⟩:=mem_iUnion.1 hx
      exact hz
  rw[he]
  exact MeasurableSet.iUnion fun k=>(MeasurableEmbedding.subtype_coe (hA k)).measurableSet_image.2 (h k hV)

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)
variable {ι:Type}(H:Arch ℂ ι)
variable {Λ:Type}[MeasurableSpace Λ]
variable (idx:Λ→Fin m)(x:Λ→ℝ)(hidx:Measurable idx)(hx:Measurable x)
variable (u:ℕ→ℚ×ℚ)(k:Λ→ℕ)(hk:Measurable k)
def lo(ℓ:Λ):ℝ:=(u (k ℓ)).1
def hi(ℓ:Λ):ℝ:=(u (k ℓ)).2
def g(ℓ:Λ)(s:ℝ):ℂ:=leaf (L (idx ℓ)) (x ℓ) s
include hidx hx in
theorem actual_g_meas:Measurable (fun z:Λ×ℝ=>g L idx x z.1 z.2):=by
  apply actual_measurable_from_strata (idx∘Prod.fst) (hidx.comp measurable_fst)
  intro j
  have hQ:Measurable (fun z:↥((idx∘Prod.fst)⁻¹'({j}:Set (Fin m)))=>
      (L j).endpoint (linePt (x z.val.1) z.val.2)):=
    (L j).actual_endpoint_measurable.comp (by unfold linePt;fun_prop)
  exact measurable_congr_pointwise hQ (fun z=>by
    have he:idx z.val.1=j:=z.property
    dsimp only [g,leaf]
    exact congrFun (congrArg (fun i => (L i).endpoint) he.symm) _)
variable (hGood:∀ℓ,∀s∈Icc (lo u k ℓ) (hi u k ℓ),linePt (x ℓ) s∈(L (idx ℓ)).Good)
variable (hF:∀ℓ,{s∈Icc (lo u k ℓ) (hi u k ℓ)|g L idx x ℓ s∈boundarySet H}.Finite)
def heightSet(ℓ:Λ):Finset ℝ:=(hF ℓ).toFinset
def count(ℓ:Λ):ℕ:=(heightSet L H idx x u k hF ℓ).card
def sorted(j:ℕ)(ℓ:Λ):ℝ:=
  let R:=heightSet L H idx x u k hF ℓ
  if hj:j<R.card then R.orderEmbOfFin rfl ⟨j,hj⟩ else 0

/-- Individual genuine physical stratum: fixed original diagram
index and fixed rational compact good interval. -/
def stratum (v:Fin m×ℕ):Set Λ:=(fun ℓ=>(idx ℓ,k ℓ))⁻¹'{v}
def stratumReal(v:Fin m×ℕ):Set ℝ:=x '' stratum idx k v
include hGood in
theorem actual_stratum_good(v:Fin m×ℕ)(y:stratumReal idx x k v)
    (s:ℝ)(hs:s∈Icc ((u v.2).1:ℝ) ((u v.2).2:ℝ)):
    linePt y.val s∈(L v.1).Good:=by
  obtain ⟨ℓ,hℓ,he⟩:=y.property
  have hv:(idx ℓ,k ℓ)=v:=hℓ
  have hIdxEq:idx ℓ=v.1:=congrArg Prod.fst hv
  have hk':k ℓ=v.2:=congrArg Prod.snd hv
  have hs':s∈Icc (lo u k ℓ) (hi u k ℓ):=by simpa[lo,hi,hk'] using hs
  rw [←congrArg (fun i => (L i).Good) hIdxEq, ← he]
  exact hGood ℓ s hs'
include hF in
theorem actual_stratum_finite(v:Fin m×ℕ)(y:stratumReal idx x k v):
    {s∈Icc ((u v.2).1:ℝ) ((u v.2).2:ℝ)|leaf (L v.1) y.val s∈boundarySet H}.Finite:=by
  obtain ⟨ℓ,hℓ,he⟩:=y.property
  have hv:(idx ℓ,k ℓ)=v:=hℓ
  have hIdxEq:idx ℓ=v.1:=congrArg Prod.fst hv
  have hk':k ℓ=v.2:=congrArg Prod.snd hv
  rw [←congrArg (fun i => leaf (L i)) hIdxEq, ←he]
  simpa only [lo,hi,hk',g] using hF ℓ

def stratumCoord(v:Fin m×ℕ):stratum idx k v→stratumReal idx x k v:=
  fun ℓ=>⟨x ℓ.val,⟨ℓ.val,ℓ.property,rfl⟩⟩
include hx in
theorem actual_stratum_coord_meas(v:Fin m×ℕ):Measurable (stratumCoord idx x k v):=by
  unfold stratumCoord
  apply Measurable.subtype_mk
  exact hx.comp measurable_subtype_coe

/-- Exact sorted contact rows on the literal stratum. -/
theorem actual_stratum_heights(v:Fin m×ℕ)(ℓ:stratum idx k v):
    heightSet L H idx x u k hF ℓ.val=
    contactHeights
      (relation (L v.1) H (l:=((u v.2).1:ℝ)) (r:=((u v.2).2:ℝ)) (S₀:=stratumReal idx x k v))
      (Subtype.val:Icc ((u v.2).1:ℝ) ((u v.2).2:ℝ)→ℝ)
      (actual_contact_fiber_finite (L v.1) H (actual_stratum_finite L H idx x u k hF v))
      (stratumCoord idx x k v ℓ):=by
  have hv:(idx ℓ.val,k ℓ.val)=v:=ℓ.property
  have hidx':idx ℓ.val=v.1:=congrArg Prod.fst hv
  have hk':k ℓ.val=v.2:=congrArg Prod.snd hv
  ext s
  simp only[heightSet,Set.Finite.mem_toFinset,contactHeights,Finset.mem_image,Set.Finite.mem_toFinset]
  change (s∈Icc (lo u k ℓ.val) (hi u k ℓ.val)∧g L idx x ℓ.val s∈boundarySet H)↔
    ∃z:Icc ((u v.2).1:ℝ) ((u v.2).2:ℝ),
      leaf (L v.1) (x ℓ.val) z.val∈boundarySet H∧z.val=s
  simp only[lo,hi,hk',g]
  rw [←congrArg (fun i => leaf (L i)) hidx']
  exact ⟨fun h=>⟨⟨s,h.1⟩,h.2,rfl⟩,by rintro ⟨z,hz,rfl⟩;exact ⟨z.property,hz⟩⟩

include hidx hx hk hGood in
theorem actual_full_count_meas:Measurable (count L H idx x u k hF):=by
  apply actual_measurable_from_strata (fun ℓ=>(idx ℓ,k ℓ)) (hidx.prodMk hk)
  intro v
  have hLocal:=actual_contactCount_measurable (L v.1) H
    (hGood:=actual_stratum_good L idx x u k hGood v)
    (actual_stratum_finite L H idx x u k hF v)
  exact measurable_congr_pointwise (hLocal.comp (actual_stratum_coord_meas idx x hx k v))
    (fun ℓ => congrArg Finset.card (actual_stratum_heights L H idx x u k hF v ℓ).symm)
include hidx hx hk hGood in
theorem actual_full_sorted_meas(j:ℕ):Measurable (sorted L H idx x u k hF j):=by
  apply actual_measurable_from_strata (fun ℓ=>(idx ℓ,k ℓ)) (hidx.prodMk hk)
  intro v
  have hLocal:=actual_contactAt_measurable (L v.1) H
    (hGood:=actual_stratum_good L idx x u k hGood v)
    (actual_stratum_finite L H idx x u k hF v) j 0
  exact measurable_congr_pointwise (hLocal.comp (actual_stratum_coord_meas idx x hx k v))
    (fun ℓ => congrArg (fun R : Finset ℝ =>
      if hj : j < R.card then R.orderEmbOfFin rfl ⟨j,hj⟩ else 0)
      (actual_stratum_heights L H idx x u k hF v ℓ).symm)

theorem actual_sorted_exact(ℓ:Λ){j:ℕ}(hj:j<count L H idx x u k hF ℓ):
    sorted L H idx x u k hF j ℓ∈Icc (lo u k ℓ) (hi u k ℓ)∧
      g L idx x ℓ (sorted L H idx x u k hF j ℓ)∈boundarySet H:=by
  have hM:sorted L H idx x u k hF j ℓ∈heightSet L H idx x u k hF ℓ:=by
    unfold count at hj
    dsimp only [sorted]
    rw[dif_pos hj]
    exact Finset.orderEmbOfFin_mem _ _ _
  exact (hF ℓ).mem_toFinset.1 hM
theorem actual_sorted_all(ℓ:Λ)(s:ℝ)(hs:s∈Icc (lo u k ℓ) (hi u k ℓ))
    (hC:g L idx x ℓ s∈boundarySet H):
    ∃j<count L H idx x u k hF ℓ,sorted L H idx x u k hF j ℓ=s:=by
  let T:=heightSet L H idx x u k hF ℓ
  have hM:s∈T:=(hF ℓ).mem_toFinset.2 ⟨hs,hC⟩
  have hR:range (T.orderEmbOfFin rfl)=(T:Set ℝ):=T.range_orderEmbOfFin _
  obtain ⟨j,hj⟩:=show s ∈ range (T.orderEmbOfFin rfl) by rw[hR];exact hM
  refine ⟨j,j.isLt,?_⟩
  dsimp only [sorted]
  have hjlt : j.val < (heightSet L H idx x u k hF ℓ).card := j.isLt
  rw[dif_pos hjlt]
  exact hj
theorem actual_sorted_mono(ℓ:Λ){i j:ℕ}(hij:i<j)(hj:j<count L H idx x u k hF ℓ):
    sorted L H idx x u k hF i ℓ<sorted L H idx x u k hF j ℓ:=by
  unfold count at hj
  dsimp only [sorted]
  rw[dif_pos (hij.trans hj),dif_pos hj]
  exact (Finset.orderEmbOfFin _ rfl).strictMono hij
end GeneralMultibrot.ActualALContactStrata

/-
Private all-degree Multibrot AL1.1. Two genuine chosen marked proper
returns and two true nested nonproper inclusions commute exactly on
the actual filled source. Equality is forced by the physical
polynomial projection and a true shared compact-cap anchor, NOT by
assuming the filled immersion globally one-to-one.
-/
module
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualFilledReturnCommutation

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualFilledReturnCommutation
noncomputable section
namespace GeneralMultibrot.ActualNestedFilledReturnSquare

/-- Exact genuine commute square under a true marked compact phase
return. Both horizontal maps are the actual constructed nonproper
inclusions, both vertical maps actual marked proper returns over one
and the same physical map F. -/
theorem actual_nested_filled_return_square {Y₀ Y₁ Z₀ Z₁ K₀ K₁ L₀ L₁:Set ℂ}
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Z₀ L₀)(B₁:FilledEnd Z₁ L₁)
    (hSub₀:L₀⊆K₀)(hSub₁:L₁⊆K₁)
    (U:NestedInclusion A₀ B₀)(V:NestedInclusion A₁ B₁)
    {F:ℂ→ℂ}{e e':ℕ}(R:MarkedReturn A₀ A₁ F e)(S:MarkedReturn B₀ B₁ F e')
    (hL:L₀.Nonempty)(hF:MapsTo F L₀ L₁):
    EqOn (S.G∘U.G) (V.G∘R.G) A₀.D:=by
  obtain ⟨x,hx⟩:=hL
  let z:=A₀.H x
  have hxC:z∈A₀.C:=A₀.HC ▸ mem_image_of_mem A₀.H (hSub₀ hx)
  have hzD:=A₀.CD hxC
  have hLeft:(S.G∘U.G) z∈B₁.C:=S.cap (U.cap (mem_image_of_mem A₀.H hx))
  have hFxC:A₁.H (F x)∈A₁.C:=A₁.HC ▸ mem_image_of_mem A₁.H (hSub₁ (hF hx))
  have hRz:R.G z=A₁.H (F x):=by
    apply A₁.Qcap.injOn (R.cap hxC) hFxC
    rw [R.rel _ hzD,show A₀.Q z=x from A₀.QH (A₀.KV (hSub₀ hx)),
      show A₁.Q (A₁.H (F x))=F x from A₁.QH (A₁.KV (hSub₁ (hF hx)))]
  have hRight:(V.G∘R.G) z∈B₁.C:=by
    change V.G (R.G z)∈B₁.C
    rw [hRz]
    exact V.cap (mem_image_of_mem A₁.H (hF hx))
  refine actual_filled_marked_compositions_equal B₁ A₀.Dsimply.isPathConnected.isConnected.isPreconnected
    (S.diff.continuousOn.comp U.diff.continuousOn U.maps)
    (V.diff.continuousOn.comp R.diff.continuousOn R.maps)
    (S.maps.comp U.maps) ?_ hzD hLeft hRight
  intro w hw
  change B₁.Q (S.G (U.G w))=B₁.Q (V.G (R.G w))
  rw [S.rel _ (U.maps hw),U.rel _ hw,V.rel _ (R.maps hw),R.rel _ hw]

end GeneralMultibrot.ActualNestedFilledReturnSquare

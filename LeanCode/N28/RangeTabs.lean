import N28.LD48x16
import N28.LD64
import N28.LD64x24
import N28.LD64x32
import N28.LD64x40
import N28.LD80x16
import N28.LD96x32
import N28.LD96x48
/-! Signed row tables with an exact interval selector. -/
namespace N28.RangeTabs
open Tammes.CertK
noncomputable def tables : Range.Tables :=
  ⟨LD48x16.tab, LD64.tab, LD64x24.tab, LD64x32.tab, LD64x40.tab, LD80x16.tab, LD96x32.tab, LD96x48.tab⟩
end N28.RangeTabs

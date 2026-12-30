import Tammes.ClipGen
import N28.RangeTabs
set_option maxHeartbeats 0
noncomputable section
namespace N28.LE48x16
open Tammes.CertK
extra_lite N28.LC48x16 N28.LD48x16 1
def tab : Range.Tab := ⟨N28.LC48x16.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE48x16
end

noncomputable section
namespace N28.LE64
open Tammes.CertK
extra_lite N28.LC64 N28.LD64 9
def tab : Range.Tab := ⟨N28.LC64.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE64
end

noncomputable section
namespace N28.LE64x24
open Tammes.CertK
extra_lite N28.LC64x24 N28.LD64x24 1
def tab : Range.Tab := ⟨N28.LC64x24.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE64x24
end

noncomputable section
namespace N28.LE64x32
open Tammes.CertK
extra_lite N28.LC64x32 N28.LD64x32 4
def tab : Range.Tab := ⟨N28.LC64x32.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE64x32
end

noncomputable section
namespace N28.LE64x40
open Tammes.CertK
extra_lite N28.LC64x40 N28.LD64x40 4
def tab : Range.Tab := ⟨N28.LC64x40.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE64x40
end

noncomputable section
namespace N28.LE80x16
open Tammes.CertK
extra_lite N28.LC80x16 N28.LD80x16 2
def tab : Range.Tab := ⟨N28.LC80x16.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE80x16
end

noncomputable section
namespace N28.LE96x32
open Tammes.CertK
extra_lite N28.LC96x32 N28.LD96x32 5
def tab : Range.Tab := ⟨N28.LC96x32.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE96x32
end

noncomputable section
namespace N28.LE96x48
open Tammes.CertK
extra_lite N28.LC96x48 N28.LD96x48 8
def tab : Range.Tab := ⟨N28.LC96x48.L, ⟨⟨⟨k0, k1, k2⟩, ⟨k3, k4, k5⟩, ⟨k6, k7, k8⟩⟩, ⟨⟨k9, k10, k11⟩, ⟨k12, k13, k14⟩, ⟨k15, k16, k17⟩⟩, ⟨⟨k18, k19, k20⟩, ⟨k21, k22, k23⟩, ⟨k24, k25, k26⟩⟩⟩⟩
end N28.LE96x48
end

noncomputable def N28.ClipTabs.tables : Tammes.CertK.Range.Tables := ⟨N28.LE48x16.tab, N28.LE64.tab, N28.LE64x24.tab, N28.LE64x32.tab, N28.LE64x40.tab, N28.LE80x16.tab, N28.LE96x32.tab, N28.LE96x48.tab⟩

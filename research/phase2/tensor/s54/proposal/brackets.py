"""Test both excursions against the original R355 filters, including the full flanks."""
import subprocess
import tempfile
from pathlib import Path

src = Path(__file__).resolve().parents[2] / "schedule"
cpp = (src / "schedule.cpp").read_text().split("int main() {", 1)[0]
cpp += r'''
int main() {
    graph();
    visit(component, "");
    string small = string(22,'0') + "101" + string(76,'0');
    check(allowed(small));
    check(empty_layer(small, 2600));
    cout << "22 whites, 101, 76 whites excluded" << endl;
    for (int h : {2, 3}) {
        for (int n : {84, 128}) {
            if (h == 3 && n == 84) continue;
            string w = string(n,'0') + "1" + string(h-1,'0') + "1" + string(n,'0');
            check(allowed(w));
            cout << "spacing " << h << ", " << w.size() << " samples, all 28-factors admitted" << endl;
            for (int budget : {800, 2600, 8000}) {
                widest = 0;
                bool excluded = empty_layer(w, budget);
                cout << "budget " << budget << ", widest " << widest << ", "
                     << (excluded ? "excluded" : "unresolved") << endl;
                if (excluded) break;
                if (h==2 && budget==2600) throw runtime_error("missing exclusion");
            }
        }
    }
}
'''
with tempfile.TemporaryDirectory() as temp:
    exe = Path(temp) / "flanks"
    subprocess.run(["clang++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
                    "-x", "c++", "-", "-o", exe], input=cpp, text=True, check=True)
    subprocess.run([exe], check=True)
